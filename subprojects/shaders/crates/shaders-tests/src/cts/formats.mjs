// What the stand-in for a GPU has to know of the formats of textures: how large a block of texels is, and what can be used with a filter (WebGPU §26.1). What the bytes mean, the Lean program knows.

/** The format of one aspect of a format with depth and stencil (WebGPU §26.1.2.1); the format itself for any other. */
export function formatOf(format, aspect) {
  if (aspect === "stencil-only") return "stencil8";
  return format.replace(/-stencil8$/, "");
}

/** The size of a texel block in texels, and its bytes. */
export function blockOf(format) {
  const astc = format.match(/^astc-(\d+)x(\d+)-/);
  if (astc !== null) return { width: +astc[1], height: +astc[2], bytes: 16 };
  const four = (bytes) => ({ width: 4, height: 4, bytes });
  if (/^(bc[14]|etc2-rgb8|eac-r11)/.test(format)) return four(8);
  if (/^(bc|etc2|eac)/.test(format)) return four(16);
  const one = (bytes) => ({ width: 1, height: 1, bytes });
  if (/^(rgb9e5|rgb10a2|rg11b10)/.test(format)) return one(4);
  if (format === "stencil8") return one(1);
  if (format === "depth16unorm") return one(2);
  if (format.startsWith("depth")) return one(4);
  const [, channels, bits] = format.match(/^([rgba]+)(\d+)/);
  return one((channels.length * bits) / 8);
}

/** Whether a format supports the sample type "float", with what the features add to it (WebGPU §25, §26.1). */
export function isFilterable(format, features) {
  if (/(uint|sint)$/.test(format) || /^(depth|stencil)/.test(format)) return false;
  if (/^r(g|gba)?32float$/.test(format)) return features.has("float32-filterable");
  // “… allows … on textures with formats r16unorm, …” brings no filter for them.
  if (/^r(g|gba)?16(unorm|snorm)$/.test(format)) return false;
  return true;
}
