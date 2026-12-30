// The other end of the pipe: a line of JSON for each question, and one for its answer. Both wait, so a call of the GPU is over when it returns, and no test sees its commands in another
// order than it has given them.
import fs from "node:fs";

const chunk = Buffer.allocUnsafe(1 << 16);
let before = [];

/** The next line, or null at the end. */
export function readLine() {
  for (;;) {
    const last = before.at(-1);
    const end = last === undefined ? -1 : last.indexOf(10);
    if (end >= 0) {
      const line = Buffer.concat([...before.slice(0, -1), last.subarray(0, end)]).toString("utf8");
      before = [last.subarray(end + 1)];
      return line;
    }
    const read = fs.readSync(0, chunk, 0, chunk.length, null);
    if (read === 0) return null;
    before.push(Buffer.from(chunk.subarray(0, read)));
  }
}

export function writeLine(value) {
  let bytes = Buffer.from(JSON.stringify(value) + "\n", "utf8");
  while (bytes.length > 0) bytes = bytes.subarray(fs.writeSync(1, bytes));
}

/** The Lean program has no answer, and the case is over. */
let isOver = false;
export const reset = () => {
  isOver = false;
};

/** Ask the Lean program. */
export function ask(request) {
  if (!isOver) {
    writeLine({ ask: request });
    const answer = JSON.parse(readLine());
    if (!answer.over) return answer;
    isOver = true;
  }
  throw new Error("the case is over");
}

export const hex = (view) =>
  (ArrayBuffer.isView(view) ? Buffer.from(view.buffer, view.byteOffset, view.byteLength) : Buffer.from(view)).toString("hex");
