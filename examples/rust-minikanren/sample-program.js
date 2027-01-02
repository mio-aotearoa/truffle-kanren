// Real multi-function JavaScript program compiled to a 31-section Bun AOT binary
// (.bunaot) by native rustc-compiled Bun AOT code and decompiled back to runnable JS
// via miniKanren (rust.scm).

export function mixHash(x, y) {
  const sum = x + 2;
  const scaled = sum * 3;
  return (scaled & 255) | (y << 8);
}

export function isNotFive(n) {
  return n !== 5;
}

export function isZeroNegated(n) {
  return !(n === 0);
}

export function negOffset(a, b) {
  const diff = a - 1;
  return -(diff * (b + 4));
}

export function invertAndAdd(mask, delta) {
  return ~mask + delta;
}
