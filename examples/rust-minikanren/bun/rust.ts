import { eq, run, type Goal, type LogicVar, type Term } from "./minikanren";

type Expr =
  | { kind: "int"; value: number }
  | { kind: "bool"; value: boolean }
  | { kind: "var"; name: string }
  | { kind: "add"; left: Expr; right: Expr }
  | { kind: "eq"; left: Expr; right: Expr }
  | { kind: "if"; test: Expr; thenBranch: Expr; elseBranch: Expr }
  | { kind: "let"; name: string; value: Expr; body: Expr };

type Environment = ReadonlyMap<string, Term>;

function lookup(name: string, environment: Environment): Term | undefined {
  return environment.get(name);
}

function evalExpr(expr: Expr, environment: Environment): Term {
  switch (expr.kind) {
    case "int":
    case "bool":
      return expr.value;
    case "var": {
      const value = lookup(expr.name, environment);
      if (value === undefined) throw new Error(`unknown Rust variable: ${expr.name}`);
      return value;
    }
    case "add": {
      const left = evalExpr(expr.left, environment);
      const right = evalExpr(expr.right, environment);
      if (typeof left !== "number" || typeof right !== "number") {
        throw new Error("Rust + requires integer operands");
      }
      return left + right;
    }
    case "eq":
      return evalExpr(expr.left, environment) === evalExpr(expr.right, environment);
    case "if":
      return evalExpr(expr.test, environment)
        ? evalExpr(expr.thenBranch, environment)
        : evalExpr(expr.elseBranch, environment);
    case "let": {
      const next = new Map(environment);
      next.set(expr.name, evalExpr(expr.value, environment));
      return evalExpr(expr.body, next);
    }
  }
}

export function rustEvalo(program: Expr, result: LogicVar): Goal {
  return (state) => eq(result, evalExpr(program, new Map()))(state);
}

export function evaluate(program: Expr): Term {
  const answers = run(1, 1, ([result]) => rustEvalo(program, result));
  if (answers.length === 0) throw new Error("Rust relation produced no answer");
  return answers[0][0];
}

export function sampleProgram(): Expr {
  return {
    kind: "let",
    name: "answer",
    value: { kind: "add", left: { kind: "int", value: 20 }, right: { kind: "int", value: 22 } },
    body: { kind: "var", name: "answer" },
  };
}

type Token = string;

function tokenize(source: string): Token[] {
  const tokens: Token[] = [];
  const pattern = /\s+|([A-Za-z_][A-Za-z0-9_]*)|(\d+)|(==|[+{}();=])/gy;
  let at = 0;
  while (at < source.length) {
    pattern.lastIndex = at;
    const match = pattern.exec(source);
    if (match === null) throw new Error(`Rust parser: unexpected input at ${at}`);
    at = pattern.lastIndex;
    if (match[0].trim().length > 0) tokens.push(match[1] ?? match[2] ?? match[3]);
  }
  return tokens;
}

export function parseRust(source: string): Expr {
  const tokens = tokenize(source);
  let position = 0;
  const peek = (): string => tokens[position] ?? "<eof>";
  const take = (expected?: string): string => {
    const token = peek();
    if (expected !== undefined && token !== expected) {
      throw new Error(`Rust parser: expected ${expected}, got ${token}`);
    }
    position++;
    return token;
  };
  const expression = (): Expr => {
    if (peek() === "if") {
      take("if");
      const test = expression();
      take("{");
      const thenBranch = expression();
      take("}");
      take("else");
      take("{");
      const elseBranch = expression();
      take("}");
      return { kind: "if", test, thenBranch, elseBranch };
    }
    if (peek() === "let") {
      take("let");
      const name = take();
      take("=");
      const value = expression();
      take(";");
      return { kind: "let", name, value, body: expression() };
    }
    let result: Expr;
    const token = take();
    if (/^\d+$/.test(token)) result = { kind: "int", value: Number(token) };
    else if (token === "true" || token === "false") result = { kind: "bool", value: token === "true" };
    else result = { kind: "var", name: token };
    while (peek() === "+" || peek() === "==") {
      const operator = take();
      const right = expression();
      result = operator === "+" ? { kind: "add", left: result, right } : { kind: "eq", left: result, right };
    }
    return result;
  };
  if (peek() === "fn") {
    take("fn");
    take("main");
    take("(");
    take(")");
    take("{");
  }
  const result = expression();
  if (peek() === ";") take(";");
  if (peek() === "}") take("}");
  if (position !== tokens.length) throw new Error(`Rust parser: unexpected token ${peek()}`);
  return result;
}

export type { Expr };

