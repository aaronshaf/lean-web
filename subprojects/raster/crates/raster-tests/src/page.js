// Makes each scene's calls on a canvas, fills the path that is there in the end with black, and writes the coverage of its
// pixels on a line, in hexadecimal digits, and then the names of what its calls threw.
const scenes = ["SCENES"];
const digits = Array.from({ length: 256 }, (_, n) => n.toString(16).padStart(2, "0"));
const calls = {
  M: "moveTo",
  L: "lineTo",
  Q: "quadraticCurveTo",
  C: "bezierCurveTo",
  Z: "closePath",
  arc: "arc",
  ellipse: "ellipse",
  arcTo: "arcTo",
  rect: "rect",
  roundRect: "roundRect",
  beginPath: "beginPath",
};

// A canvas has no switch for antialiasing, but an SVG image has one, and can be drawn on it. SVG's numbers are read digit by
// digit in binary32, which is exact for integers only: so the image is in 1024ths of a pixel.
function image({ width, height, rule, path }) {
  const data = path.map(([call, ...numbers]) => call + numbers.map((x) => x * 1024).join(" ")).join("");
  const box = `width="${width}" height="${height}" viewBox="0 0 ${width * 1024} ${height * 1024}"`;
  const shape = `<path shape-rendering="crispEdges" fill-rule="${rule}" d="${data}"/>`;
  const image = new Image();
  image.src = `data:image/svg+xml,<svg xmlns="http://www.w3.org/2000/svg" ${box}>${shape}</svg>`;
  return image;
}

function call(context, path, rule) {
  const thrown = [];
  for (const [name, ...numbers] of path) {
    if (name === "fill") {
      context.fill(rule);
      continue;
    }
    // What JSON has no number for is a string.
    const values = numbers.map(Number);
    if (name === "roundRect") {
      const radii = values.splice(4);
      values.push(Array.from({ length: radii.length / 2 }, (_, i) => ({ x: radii[2 * i], y: radii[2 * i + 1] })));
    }
    try {
      context[calls[name]](...values);
    } catch (error) {
      thrown.push(" " + error.name);
    }
  }
  return thrown;
}

function draw(scene, image) {
  const { width, height, rule, matrix, path } = scene;
  const canvas = document.createElement("canvas");
  Object.assign(canvas, { width, height });
  // A canvas that is read is drawn on by the processor and not by a graphics card.
  const context = canvas.getContext("2d", { willReadFrequently: true });
  let thrown = [];
  if (image) context.drawImage(image, 0, 0);
  else {
    if (matrix) context.setTransform(...matrix.map(Number));
    thrown = call(context, [...path, ["fill"]], rule);
  }
  const { data } = context.getImageData(0, 0, width, height);
  let line = "";
  for (let i = 3; i < data.length; i += 4) line += digits[data[i]];
  return line + thrown.join("");
}

const images = scenes.map((scene) => (scene.aliased ? image(scene) : null));
// The page is done when its images are, and what it writes then is still seen.
addEventListener("load", () => {
  document.querySelector("pre").textContent = scenes.map((scene, i) => draw(scene, images[i])).join("\n");
});
