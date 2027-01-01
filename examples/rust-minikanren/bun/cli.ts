import { evaluate, parseRust } from "./rust";

const source = Bun.argv[2] === undefined
  ? "fn main() { let answer = 20 + 22; answer }"
  : await Bun.file(Bun.argv[2]).text();

console.log(evaluate(parseRust(source)));
