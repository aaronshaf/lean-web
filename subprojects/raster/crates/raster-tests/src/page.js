// Fills each scene's path with black, and writes the coverage of its pixels on a line, in hexadecimal digits.
const scenes = ["SCENES"];
const digits = Array.from({ length: 256 }, (_, n) => n.toString(16).padStart(2, "0"));
const calls = { M: "moveTo", L: "lineTo", Q: "quadraticCurveTo", C: "bezierCurveTo", Z: "closePath" };
const lines = scenes.map(({ width, height, rule, path }) => {
  const canvas = document.createElement("canvas");
  Object.assign(canvas, { width, height });
  // A canvas that is read is drawn on by the processor and not by a graphics card.
  const context = canvas.getContext("2d", { willReadFrequently: true });
  context.beginPath();
  for (const [step, ...numbers] of path) context[calls[step]](...numbers);
  context.fill(rule);
  const { data } = context.getImageData(0, 0, width, height);
  let line = "";
  for (let i = 3; i < data.length; i += 4) line += digits[data[i]];
  return line;
});
document.querySelector("pre").textContent = lines.join("\n");
