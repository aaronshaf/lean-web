// Makes each scene's calls on a canvas, or draws an SVG image on it, and writes the alpha of its pixels on a line, in
// hexadecimal digits, and then the names of what its calls threw.
const scenes = ["SCENES"];
const digits = Array.from({ length: 256 }, (_, n) => n.toString(16).padStart(2, "0"));
const names = { M: "moveTo", L: "lineTo", Q: "quadraticCurveTo", C: "bezierCurveTo", Z: "closePath" };
const words = ["fill", "lineCap", "lineJoin"];
const properties = ["lineCap", "lineDashOffset", "lineJoin", "lineWidth", "miterLimit"];

// How many pixels an image is larger than its canvas, on each side. A browser leaves out what is beside an image by a box that it
// has for the shape, and Skia draws thin lines a little beyond that. The matrix is the same as without it, to the last bit.
const margin = 16;

// A canvas has no switch for antialiasing, but an SVG image has one, and can be drawn on it. SVG's numbers are read digit by
// digit in binary32, which is exact for integers only: so the image is in 1024ths of a pixel.
function image({ width, height, image, path }) {
  const { aliased, rule, matrix = [1, 0, 0, 1, 0, 0], stroke, cap, join } = image;
  const [w, h] = [width + 2 * margin, height + 2 * margin];
  const box = `width="${w}" height="${h}" viewBox="${[-margin, -margin, w, h].map((x) => x * 1024).join(" ")}"`;
  let paint = `transform="matrix(${matrix.join(" ")})" fill-rule="${rule}"`;
  if (aliased) paint += ' shape-rendering="crispEdges"';
  if (stroke) {
    const [breadth, limit, offset, ...dashes] = stroke;
    paint += ` fill="none" stroke="black" stroke-width="${breadth}" stroke-miterlimit="${limit}"`;
    paint += ` stroke-linecap="${cap}" stroke-linejoin="${join}"`;
    if (dashes.length > 0) paint += ` stroke-dasharray="${dashes.join(" ")}" stroke-dashoffset="${offset}"`;
  }
  let shape;
  if (path[0][0] === "rect") {
    const [, x, y, w, h] = path[0];
    shape = `<rect ${paint} x="${x}" y="${y}" width="${w}" height="${h}"/>`;
  } else {
    shape = `<path ${paint} d="${path.map(([call, ...numbers]) => call + numbers.join(" ")).join("")}"/>`;
  }
  const drawn = new Image();
  drawn.src = `data:image/svg+xml,<svg xmlns="http://www.w3.org/2000/svg" ${box}>${shape}</svg>`;
  return drawn;
}

function call(context, [name, ...given]) {
  // What JSON has no number for is a string.
  const values = words.includes(name) ? given : given.map(Number);
  if (name === "roundRect") {
    const radii = values.splice(4);
    values.push(Array.from({ length: radii.length / 2 }, (_, i) => ({ x: radii[2 * i], y: radii[2 * i + 1] })));
  }
  if (properties.includes(name)) context[name] = values[0];
  else if (name === "setLineDash") context.setLineDash(values);
  else if (name === "getImageData") context.getImageData(0, 0, 1, 1);
  else context[names[name] ?? name](...values);
}

function draw({ width, height, path }, image) {
  const canvas = document.createElement("canvas");
  Object.assign(canvas, { width, height });
  // A canvas that is read is drawn on by the processor and not by a graphics card.
  const context = canvas.getContext("2d", { willReadFrequently: true });
  let thrown = "";
  if (image) context.drawImage(image, -margin, -margin);
  else {
    for (const step of path) {
      try {
        call(context, step);
      } catch (error) {
        thrown += " " + error.name;
      }
    }
  }
  const { data } = context.getImageData(0, 0, width, height);
  let line = "";
  for (let i = 3; i < data.length; i += 4) line += digits[data[i]];
  return line + thrown;
}

const images = scenes.map((scene) => (scene.image ? image(scene) : null));
// The page is done when its images are, and what it writes then is still seen.
addEventListener("load", () => {
  document.querySelector("pre").textContent = scenes.map((scene, i) => draw(scene, images[i])).join("\n");
});
