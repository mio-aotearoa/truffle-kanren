export class LogicVar {
  readonly id: number;

  constructor(id: number) {
    this.id = id;
  }
}

export type Term = null | boolean | number | string | LogicVar | Term[];
export type State = Map<number, Term>;
export type Goal = (state: State) => Iterator<State>;

let nextVariable = 0;

export function variable(): LogicVar {
  return new LogicVar(nextVariable++);
}

export function walk(term: Term, state: State): Term {
  let value = term;
  while (value instanceof LogicVar) {
    const replacement = state.get(value.id);
    if (replacement === undefined) return value;
    value = replacement;
  }
  return value;
}

function occurs(variableToFind: LogicVar, term: Term, state: State): boolean {
  const pending: Term[] = [term];
  while (pending.length > 0) {
    const value = walk(pending.pop()!, state);
    if (value instanceof LogicVar) {
      if (value.id === variableToFind.id) return true;
    } else if (Array.isArray(value)) {
      for (let i = value.length - 1; i >= 0; i--) pending.push(value[i]);
    }
  }
  return false;
}

export function unify(left: Term, right: Term, state: State): State | null {
  const result = new Map(state);
  const pending: Array<[Term, Term]> = [[left, right]];
  while (pending.length > 0) {
    const pair = pending.pop()!;
    const a = walk(pair[0], result);
    const b = walk(pair[1], result);
    if (a === b) continue;
    if (a instanceof LogicVar) {
      if (occurs(a, b, result)) return null;
      result.set(a.id, b);
      continue;
    }
    if (b instanceof LogicVar) {
      if (occurs(b, a, result)) return null;
      result.set(b.id, a);
      continue;
    }
    if (Array.isArray(a) && Array.isArray(b)) {
      if (a.length !== b.length) return null;
      for (let i = a.length - 1; i >= 0; i--) pending.push([a[i], b[i]]);
      continue;
    }
    if (a !== b) return null;
  }
  return result;
}

function singleton(state: State): Iterator<State> {
  return (function* (): Generator<State> {
    yield state;
  })();
}

function empty(): Iterator<State> {
  return (function* (): Generator<State> {})();
}

function* fairMerge(streams: Iterator<State>[]): Generator<State> {
  let queue = streams;
  let head = 0;
  while (head < queue.length) {
    const stream = queue[head++];
    const next = stream.next();
    if (!next.done) {
      yield next.value;
      queue.push(stream);
    }
    if (head > 64 && head * 2 > queue.length) {
      queue = queue.slice(head);
      head = 0;
    }
  }
}

function bind(stream: Iterator<State>, goal: Goal): Iterator<State> {
  return (function* (): Generator<State> {
    const queue: Iterator<State>[] = [];
    let head = 0;
    let sourceDone = false;
    while (true) {
      if (!sourceDone) {
        const next = stream.next();
        if (next.done) sourceDone = true;
        else queue.push(goal(next.value));
      }
      if (head >= queue.length) {
        if (sourceDone) return;
        continue;
      }
      const child = queue[head++];
      const next = child.next();
      if (!next.done) {
        yield next.value;
        queue.push(child);
      }
      if (head > 64 && head * 2 > queue.length) {
        queue.splice(0, head);
        head = 0;
      }
    }
  })();
}

export function succeed(state: State): Iterator<State> {
  return singleton(state);
}

export function fail(_state: State): Iterator<State> {
  return empty();
}

export function eq(left: Term, right: Term): Goal {
  return (state) => {
    const result = unify(left, right, state);
    return result === null ? empty() : singleton(result);
  };
}

export function disj(...goals: Goal[]): Goal {
  return (state) => fairMerge(goals.map((goal) => goal(state)));
}

export function conj(...goals: Goal[]): Goal {
  return (state) => {
    let stream: Iterator<State> = singleton(state);
    for (const goal of goals) stream = bind(stream, goal);
    return stream;
  };
}

export function fresh(body: (value: LogicVar) => Goal): Goal {
  return (state) => {
    const value = variable();
    return body(value)(state);
  };
}

export function run(
  count: number | undefined,
  variableCount: number,
  makeGoal: (variables: LogicVar[]) => Goal,
): Term[][] {
  const variables: LogicVar[] = [];
  for (let i = 0; i < variableCount; i++) variables.push(variable());
  const results: Term[][] = [];
  const stream = makeGoal(variables)(new Map());
  for (let next = stream.next(); !next.done; next = stream.next()) {
    results.push(variables.map((value) => reify(value, next.value)));
    if (count !== undefined && results.length >= count) break;
  }
  return results;
}

export function reify(term: Term, state: State): Term {
  const names = new Map<number, string>();
  let nextName = 0;
  const visit = (value: Term): Term => {
    const walked = walk(value, state);
    if (walked instanceof LogicVar) {
      let name = names.get(walked.id);
      if (name === undefined) {
        name = `_.${nextName++}`;
        names.set(walked.id, name);
      }
      return name;
    }
    if (Array.isArray(walked)) return walked.map(visit);
    return walked;
  };
  return visit(term);
}

export function list(...values: Term[]): Term[] {
  return values;
}

