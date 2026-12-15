// JavaScript example
import { readFileSync } from "node:fs";

/** Doc comment for Calculator. @param {string} name */
export class Calculator {
  #secret = 42;

  constructor(name) {
    this.name = name;
  }

  @deprecated
  compute(values) {
    let total = 0;
    for (const [index, value] of values.entries()) {
      total += value * index;
    }
    return Math.max(total, 0);
  }

  get label() {
    return `calc:${this.name}`;
  }
}

const prices = [1, 2, 3];
const pattern = /[\w]+/g;
const calc = new Calculator("demo");
console.log(`${calc.label} total=${calc.compute(prices)}`);
const text = 'single';
const ratio = .5;
const big = 0xFF;
labelled: for (const p of prices) {
  if (p > 1) continue labelled;
}
