// A GPU for the tests of WebGPU's conformance suite: its shaders are checked and run by the Lean program (spec 067 FR15). The interface is spec 026's, and this stands for it until its Lean is
// there. It has what the tests of shaders use, and of WebGPU's own rules only what they look at.
import { ask, hex } from "./ask.mjs";

let last = 0;
/** The number that the Lean program knows something by. */
const number = () => ++last;

/** What a map has, whatever its key is. */
const orElse = (value, other) => (value === undefined ? other : value);

/** `GPUExtent3D` and `GPUOrigin3D`: a list or an object. */
const extent = (size) =>
  Symbol.iterator in size
    ? [size[0], orElse(size[1], 1), orElse(size[2], 1)]
    : [size.width, orElse(size.height, 1), orElse(size.depthOrArrayLayers, 1)];

// ## Errors

export class GPUError {
  constructor(message) {
    this.message = message;
  }
}
export class GPUValidationError extends GPUError {}
export class GPUOutOfMemoryError extends GPUError {}
export class GPUInternalError extends GPUError {}
export class GPUPipelineError extends DOMException {
  constructor(message, { reason }) {
    super(message, "GPUPipelineError");
    Object.defineProperty(this, "reason", { value: reason });
  }
}

// ## The adapter

/** The limits of WebGPU §3.6.2, with their defaults. */
const LIMITS = {
  maxTextureDimension1D: 8192,
  maxTextureDimension2D: 8192,
  maxTextureDimension3D: 2048,
  maxTextureArrayLayers: 256,
  maxBindGroups: 4,
  maxBindGroupsPlusVertexBuffers: 24,
  maxImmediateSize: 64,
  maxBindingsPerBindGroup: 1000,
  maxDynamicUniformBuffersPerPipelineLayout: 8,
  maxDynamicStorageBuffersPerPipelineLayout: 4,
  maxSampledTexturesPerShaderStage: 16,
  maxSamplersPerShaderStage: 16,
  maxStorageBuffersPerShaderStage: 8,
  maxStorageBuffersInVertexStage: 8,
  maxStorageBuffersInFragmentStage: 8,
  maxStorageTexturesPerShaderStage: 4,
  maxStorageTexturesInVertexStage: 4,
  maxStorageTexturesInFragmentStage: 4,
  maxUniformBuffersPerShaderStage: 12,
  maxUniformBufferBindingSize: 65536,
  maxStorageBufferBindingSize: 134217728,
  minUniformBufferOffsetAlignment: 256,
  minStorageBufferOffsetAlignment: 256,
  maxVertexBuffers: 8,
  maxBufferSize: 268435456,
  maxVertexAttributes: 16,
  maxVertexBufferArrayStride: 2048,
  maxInterStageShaderVariables: 16,
  maxColorAttachments: 8,
  maxColorAttachmentBytesPerSample: 32,
  maxComputeWorkgroupStorageSize: 16384,
  maxComputeInvocationsPerWorkgroup: 256,
  maxComputeWorkgroupSizeX: 256,
  maxComputeWorkgroupSizeY: 256,
  maxComputeWorkgroupSizeZ: 64,
  maxComputeWorkgroupsPerDimension: 65535,
};
export class GPUSupportedLimits {
  constructor(asked = {}) {
    Object.assign(this, LIMITS);
    for (const [name, value] of Object.entries(asked)) if (value !== undefined) this[name] = value;
  }
}

/** The features that a device can have, each with the enable-extension of WGSL that it belongs to, if there is one (WGSL §4.1.1). */
const FEATURES = {
  "core-features-and-limits": null,
  "shader-f16": "f16",
  "clip-distances": "clip_distances",
  "dual-source-blending": "dual_source_blending",
  subgroups: "subgroups",
  "primitive-index": "primitive_index",
  "subgroup-size-control": "subgroup_size_control",
  "atomic-vec2u-min-max": "atomic_vec2u_min_max",
  "bgra8unorm-storage": null,
  "depth-clip-control": null,
  "depth32float-stencil8": null,
  "float32-blendable": null,
  "float32-filterable": null,
  "indirect-first-instance": null,
  "rg11b10ufloat-renderable": null,
  "texture-component-swizzle": null,
  "texture-formats-tier1": null,
  "texture-formats-tier2": null,
};

/** The feature that another one brings with it (WebGPU §3.6.1.2). */
const BRINGS = {
  "texture-formats-tier2": "texture-formats-tier1",
  "texture-formats-tier1": "rg11b10ufloat-renderable",
  "subgroup-size-control": "subgroups",
};

/** WGSL §4.1.2. */
const LANGUAGE = [
  "readonly_and_readwrite_storage_textures",
  "packed_4x8_integer_dot_product",
  "unrestricted_pointer_parameters",
  "pointer_composite_access",
  "uniform_buffer_standard_layout",
  "subgroup_id",
  "subgroup_uniformity",
  "texture_and_sampler_let",
  "texture_formats_tier1",
  "linear_indexing",
  "immediate_address_space",
  "fragment_depth",
  "buffer_view",
  "swizzle_assignment",
  "atomic_vec2u_min_max",
];

const INFO = { vendor: "", architecture: "", device: "", description: "", subgroupMinSize: 4, subgroupMaxSize: 128, isFallbackAdapter: false };

/** The language features that the GPU has now. */
const language = new Set(LANGUAGE);

/** Do something on a GPU that lacks a language feature. */
export async function without(feature, run) {
  language.delete(feature);
  try {
    return await run();
  } finally {
    language.add(feature);
  }
}

export class GPUAdapter {
  features = new Set(Object.keys(FEATURES));
  limits = new GPUSupportedLimits();
  info = INFO;
  async requestDevice({ requiredFeatures = [], requiredLimits = {} } = {}) {
    const features = new Set(["core-features-and-limits"]);
    for (let feature of requiredFeatures) {
      if (!(feature in FEATURES)) throw new TypeError(`no feature ${feature}`);
      for (; feature !== undefined; feature = BRINGS[feature]) features.add(feature);
    }
    return new GPUDevice(features, new GPUSupportedLimits(requiredLimits));
  }
}
export class GPU {
  wgslLanguageFeatures = language;
  async requestAdapter() {
    return new GPUAdapter();
  }
  getPreferredCanvasFormat() {
    return "bgra8unorm";
  }
}

// ## The device

export class GPUDevice extends EventTarget {
  #scopes = [];
  #lose;
  constructor(features, limits) {
    super();
    this.features = features;
    this.limits = limits;
    this.adapterInfo = INFO;
    this.queue = new GPUQueue(this);
    this.label = "";
    this.lost = new Promise((resolve) => (this.#lose = resolve));
  }
  destroy() {
    this.#lose({ reason: "destroyed", message: "" });
  }

  /** WebGPU §22.4: the innermost scope that takes such an error has the first one. */
  raise(error, filter = "validation") {
    const scope = this.#scopes.findLast((scope) => scope.filter === filter);
    if (scope === undefined) throw error;
    scope.error ??= error;
  }
  pushErrorScope(filter) {
    this.#scopes.push({ filter, error: null });
  }
  async popErrorScope() {
    const scope = this.#scopes.pop();
    if (scope === undefined) throw new DOMException("no error scope", "OperationError");
    return scope.error;
  }

  createShaderModule({ code }) {
    return new GPUShaderModule(this, code);
  }
  /** A pipeline, and what is wrong with it if it has an error. */
  #pipeline(make) {
    const pipeline = make();
    return { pipeline, error: pipeline.refused === undefined ? null : new GPUValidationError(pipeline.refused) };
  }
  #raised({ pipeline, error }) {
    if (error !== null) this.raise(error);
    return pipeline;
  }
  async #promised({ pipeline, error }) {
    if (error !== null) throw new GPUPipelineError(error.message, { reason: "validation" });
    return pipeline;
  }
  createComputePipeline(descriptor) {
    return this.#raised(this.#pipeline(() => new GPUComputePipeline(this, descriptor)));
  }
  createComputePipelineAsync(descriptor) {
    return this.#promised(this.#pipeline(() => new GPUComputePipeline(this, descriptor)));
  }
  createBuffer(descriptor) {
    return new GPUBuffer(descriptor);
  }
  createBindGroupLayout({ entries }) {
    return new GPUBindGroupLayout([...entries]);
  }
  createPipelineLayout({ bindGroupLayouts }) {
    return new GPUPipelineLayout([...bindGroupLayouts]);
  }
  createBindGroup({ layout, entries }) {
    return new GPUBindGroup(layout, [...entries]);
  }
  createCommandEncoder() {
    return new GPUCommandEncoder();
  }
}

// ## Shaders

export class GPUShaderModule {
  #messages;
  constructor(device, code) {
    this.id = number();
    const enable = [...device.features].map((feature) => FEATURES[feature]).filter((name) => name != null);
    const said = ask({ ask: "module", id: this.id, code, enable, ...(language.size < LANGUAGE.length && { language: [...language] }) });
    // The places are those of the text, by its code points; no test looks at them.
    const message = (type, message) => ({ type, message, lineNum: 0, linePos: 0, offset: 0, length: 0 });
    this.#messages = (said.messages ?? []).map(([type, text]) => message(type, text));
    if (said.refused !== undefined) {
      this.#messages.push(message("error", said.refused));
      device.raise(new GPUValidationError(said.refused));
    }
  }
  async getCompilationInfo() {
    return { messages: this.#messages };
  }
}

/** The bits of a `double` of WebIDL: a number that is finite, for JSON has only integers here. */
const double = (value) => {
  if (!Number.isFinite(+value)) throw new TypeError("not a finite number");
  const bytes = Buffer.alloc(8);
  bytes.writeDoubleBE(+value);
  return bytes.toString("hex");
};

/** What the Lean program needs of a `GPUProgrammableStage`. */
const stageOf = ({ module, entryPoint, constants = {} }) => ({
  module: module.id,
  ...(entryPoint !== undefined && { entry: entryPoint }),
  constants: Object.entries(constants).map(([name, value]) => [name, double(value)]),
});

class Pipeline {
  #layout;
  constructor(layout) {
    this.id = number();
    this.#layout = layout;
  }
  getBindGroupLayout(index) {
    return this.#layout === "auto" ? new GPUBindGroupLayout([]) : this.#layout.groups[index];
  }
}
export class GPUComputePipeline extends Pipeline {
  constructor(device, { layout, compute }) {
    super(layout);
    this.refused = ask({ ask: "compute pipeline", id: this.id, ...stageOf(compute) }).refused;
  }
}

// ## Buffers and bindings

export class GPUBuffer {
  #ranges = null;
  #isWritten = false;
  constructor({ size, usage, label = "", mappedAtCreation = false }) {
    Object.assign(this, { id: number(), size, usage, label });
    ask({ ask: "buffer", id: this.id, size });
    if (mappedAtCreation) {
      this.#ranges = [];
      this.#isWritten = true;
    }
  }
  get mapState() {
    return this.#ranges === null ? "unmapped" : "mapped";
  }
  async mapAsync(mode) {
    this.#ranges = [];
    this.#isWritten = mode === GPUMapMode.WRITE;
  }
  getMappedRange(offset = 0, size = this.size - offset) {
    const bytes = this.read(offset, size);
    this.#ranges.push([offset, bytes]);
    return bytes;
  }
  unmap() {
    if (this.#isWritten) for (const [offset, bytes] of this.#ranges ?? []) this.write(offset, bytes);
    this.#ranges = null;
  }
  destroy() {}

  read(offset, size) {
    const { data } = ask({ ask: "read", buffer: this.id, offset, size });
    return new Uint8Array(Buffer.from(data, "hex")).buffer;
  }
  write(offset, bytes) {
    ask({ ask: "write", buffer: this.id, offset, data: hex(bytes) });
  }
}

export class GPUBindGroupLayout {
  constructor(entries) {
    this.entries = entries;
  }
}
export class GPUPipelineLayout {
  constructor(groups) {
    this.groups = groups;
  }
}

export class GPUBindGroup {
  #entries;
  constructor(layout, entries) {
    this.#entries = entries.map(({ binding, resource }) => {
      const { buffer, offset = 0, size = buffer?.size - offset } = resource instanceof GPUBuffer ? { buffer: resource } : resource;
      if (!(buffer instanceof GPUBuffer)) return { binding, resource };
      return { binding, buffer: buffer.id, offset, size };
    });
    const isDynamic = ({ buffer }) => buffer?.hasDynamicOffset;
    this.dynamic = layout.entries.filter(isDynamic).map(({ binding }) => binding).sort((a, b) => a - b);
  }
  /** What is bound, with the offsets that the pass gives. */
  bound(group, offsets) {
    return this.#entries.map((entry) => {
      const place = this.dynamic.indexOf(entry.binding);
      return { group, ...entry, ...(place >= 0 && { offset: entry.offset + offsets[place] }) };
    });
  }
}

// ## Commands

export class GPUCommandBuffer {
  constructor(commands) {
    this.commands = commands;
  }
}

/** Run a shader. */
const run = (device, request) => {
  const said = ask(request);
  if (said.refused !== undefined) device.raise(new GPUValidationError(said.refused));
};

/** What all encoders have. */
class Encoder {
  pushDebugGroup() {}
  popDebugGroup() {}
  insertDebugMarker() {}
}

class Pass extends Encoder {
  #groups = [];
  #immediates = Buffer.alloc(LIMITS.maxImmediateSize);
  constructor(commands) {
    super();
    this.commands = commands;
  }
  setPipeline(pipeline) {
    this.pipeline = pipeline;
  }
  setBindGroup(index, group, offsets = [], start = 0, length = offsets.length) {
    // A command that is recorded keeps the groups that were set when it was.
    this.#groups = [...this.#groups];
    this.#groups[index] = group?.bound(index, [...offsets].slice(start, start + length)) ?? [];
  }
  setImmediates(offset, data, dataOffset = 0, size) {
    const width = ArrayBuffer.isView(data) ? (data.BYTES_PER_ELEMENT ?? 1) : 1;
    const bytes = ArrayBuffer.isView(data) ? Buffer.from(data.buffer, data.byteOffset, data.byteLength) : Buffer.from(data);
    const from = dataOffset * width;
    this.#immediates = Buffer.from(this.#immediates);
    bytes.copy(this.#immediates, offset, from, size === undefined ? bytes.length : from + size * width);
  }
  /** What the shaders find when the command runs. */
  bound() {
    return { bindings: this.#groups.flat().filter((entry) => entry !== undefined), immediates: this.#immediates.toString("hex") };
  }
  end() {}
}

export class GPUComputePassEncoder extends Pass {
  dispatchWorkgroups(x, y = 1, z = 1) {
    const request = { ask: "dispatch", pipeline: this.pipeline.id, count: [x, y, z], ...this.bound() };
    this.commands.push((device) => run(device, request));
  }
  dispatchWorkgroupsIndirect(buffer, offset) {
    const request = { ask: "dispatch", pipeline: this.pipeline.id, ...this.bound() };
    this.commands.push((device) => run(device, { ...request, count: [...new Uint32Array(buffer.read(offset, 12))] }));
  }
}

export class GPUCommandEncoder extends Encoder {
  #commands = [];
  beginComputePass() {
    return new GPUComputePassEncoder(this.#commands);
  }
  copyBufferToBuffer(from, ...rest) {
    const [fromOffset, to, toOffset, size] = rest[0] instanceof GPUBuffer ? [0, rest[0], 0, rest[1]] : rest;
    const all = size ?? from.size - fromOffset;
    this.#commands.push(() => ask({ ask: "copy", from: from.id, start: fromOffset, buffer: to.id, offset: toOffset, size: all }));
  }
  clearBuffer(buffer, offset = 0, size = buffer.size - offset) {
    this.#commands.push(() => buffer.write(offset, new Uint8Array(size)));
  }
  finish() {
    return new GPUCommandBuffer(this.#commands);
  }
}

export class GPUQueue {
  constructor(device) {
    this.device = device;
  }
  submit(buffers) {
    for (const { commands } of buffers) for (const command of commands) command(this.device);
  }
  async onSubmittedWorkDone() {}
  writeBuffer(buffer, offset, data, dataOffset = 0, size) {
    const width = ArrayBuffer.isView(data) ? (data.BYTES_PER_ELEMENT ?? 1) : 1;
    const bytes = ArrayBuffer.isView(data) ? Buffer.from(data.buffer, data.byteOffset, data.byteLength) : Buffer.from(data);
    const from = dataOffset * width;
    buffer.write(offset, bytes.subarray(from, size === undefined ? bytes.length : from + size * width));
  }
}

// ## Flags

export const GPUBufferUsage = {
  MAP_READ: 1, MAP_WRITE: 2, COPY_SRC: 4, COPY_DST: 8, INDEX: 16, VERTEX: 32, UNIFORM: 64, STORAGE: 128, INDIRECT: 256, QUERY_RESOLVE: 512,
};
export const GPUTextureUsage = { COPY_SRC: 1, COPY_DST: 2, TEXTURE_BINDING: 4, STORAGE_BINDING: 8, RENDER_ATTACHMENT: 16, TRANSIENT_ATTACHMENT: 32 };
export const GPUShaderStage = { VERTEX: 1, FRAGMENT: 2, COMPUTE: 4 };
export const GPUMapMode = { READ: 1, WRITE: 2 };
export const GPUColorWrite = { RED: 1, GREEN: 2, BLUE: 4, ALPHA: 8, ALL: 15 };
