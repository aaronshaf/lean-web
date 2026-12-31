import Codecs.Av1.Decode
import Heif.Mini
import Heif.Transform
import Images.Limits
import Raster.Luma

/-!
# The image of an item (ISO/IEC 23008-12, 6.3 and 6.6; ISO/IEC 23000-22, 6.6; AVIF 2, 3 and 4)

An item is a coded image, or it is made of other items by the operation that its type names. What comes out of that is its reconstructed image, and with the properties that change it, one after the other, the output
image, which another item can take as its input. An item that nothing here can read is none, so that its place in a group of alternatives goes to the next one.

`Profile` says where a browser leaves the texts. `Profile.text` does what they say.
-/

namespace Heif

open Raster Raster.Sdl Mp4 Images

/-- Why there is no image. -/
inductive Stop where
  /-- The brands do not say that it is such a file. -/
  | brand
  /-- It has no `MetaBox` for images, or none that can be read. -/
  | noItems
  /-- There is no primary item. -/
  | noPrimary
  /-- An item that is asked for is not there, or is no image. -/
  | noImage (item : Nat)
  /-- A type of item, or a property that an item needs, or a version, is not known: the item is passed over. -/
  | unknown (item : Nat)
  /-- What an item says of itself is against the text. -/
  | wrong (item : Nat)
  /-- It's protected, and nothing here knows how. -/
  | isProtected (item : Nat)
  /-- An expression that is none makes the whole file an invalid one (AVIF 4.2.3.4). -/
  | invalidFile
  /-- Its bytes are not there. -/
  | noData (item : Nat) (why : NoData)
  /-- Its codec does not decode it. -/
  | codec (item : Nat)
  /-- An item that is made of itself. -/
  | cycle
  | limit (of : Limit)
deriving Repr, DecidableEq, Inhabited

/-- Whether an item is passed over when it is one of several alternatives, and the next one is tried: that is so for whatever a reader cannot decode, and for what is beyond the limits that it was given
(ISO/IEC 23000-22, 6.6). -/
def Stop.isPassedOver (own : Stop) : Bool := own != .invalidFile

/-- Where readers differ. -/
structure Profile where
  /-- The types of derived items that are known. -/
  derived : List String := ["grid", "iden", "iovl", "sato"]
  /-- The properties that change an image and are known. -/
  changes : List String := ["clap", "irot", "imir"]
  /-- Whether an item is read that says what it has in an unknown property. -/
  known : List String := ["ispe", "pasp", "colr", "pixi", "auxC", "av1C", "clli", "lsel", "a1op", "a1lx"]
  /-- Whether the alternatives of the primary item are looked at. -/
  hasAlternatives : Bool := true
  /-- Names by which an auxiliary image is known as transparency. -/
  alpha : List String := ["urn:mpeg:mpegB:cicp:systems:auxiliary:alpha", "urn:mpeg:hevc:2015:auxid:1"]
deriving Repr, Inhabited

def Profile.text : Profile := {}

/-- What an item gives, with what is said of it. -/
structure Item where
  image : Image
  colors : Nclx
  profile : Option ByteArray := none
  light : Option (Nat × Nat) := none
  /-- How wide and how high a pixel is: 1 and 1 where nothing says it. -/
  aspect : Nat × Nat := (1, 1)
  /-- Whether the colors are multiplied by the transparency. -/
  isPremultiplied : Bool := false
deriving Inhabited

/-- A file, and what there is to read it by. -/
structure Source where
  own : Meta
  around : Around
  brands : FileType
  profile : Profile := .text
  limits : Limits := {}

namespace Source

def typeOf (s : Source) (item : Nat) : String := ((s.own.infoOf[item]?).map fun own => characters own.type).getD ""

/-- The properties of an item that are known. None when it says that nobody may read it without one that is not (ISO/IEC 14496-12, 8.11.14.1). -/
def properties? (s : Source) (item : Nat) : Option (List Owned) :=
  let all := propertiesOf s.own s.around.file item
  let isKnown (one : Owned) : Bool := one.own != .other && (s.profile.known ++ s.profile.changes).contains (characters one.type)
  if all.any fun one => one.isEssential && !isKnown one then none else some (all.filter isKnown)

/-- What the texts ask of the properties of an item: at most one of a kind (6.5), but two of the colors, a profile and numbers (6.5.5.1). -/
def areDistinct (all : List Owned) : Bool := (all.map fun one => (one.type, one.own matches .profile _)).Nodup

/-- The image as it lies by its properties, one after the other as the item has them (6.3). Of those that are not essential any set can be applied; here it is all of them. None when an aperture cannot be. -/
def lie (all : List Owned) (image : Image) : Option Image := do
  let l ← all.foldlM (init := Laid.whole image.width image.height) fun l one => match one.own with
    | .rotation angle => some (l.turned angle)
    | .mirror axis => some (l.mirrored axis)
    | .aperture own => do return l.cropped (← (← own).crop? l.size.1 l.size.2)
    | _ => some l
  return if l = .whole image.width image.height then image else image.laid l

/-- The frame of a coded image: of the operating point that `a1op` names, or of the first one, the layer that `lsel` names, or the last one (AVIF 2.3.2). -/
def frame? (s : Source) (item : Nat) (all : List Owned) (data : ByteArray) : Except Stop Codecs.Frame := do
  let layer := (layer? all).filter (· != 0xFFFF)
  let choices : Codecs.Av1.Choices := { operatingPoint := (operatingPoint? all).getD 0, layers := if layer.isSome then .all else .highest }
  let limits : Codecs.Av1.Limits := match s.limits.pixels with
    | some most => { samples := most }
    | none => {}
  let decoded := Codecs.Av1.decode data (Codecs.Av1.start choices .libraries limits)
  if let .limit _ := decoded.ended then throw (.limit .pixels)
  if decoded.ended != .done then throw (.codec item)
  let frames := decoded.output.2
  let chosen : Option Codecs.Frame := match layer with
    | some id => frames.reverse.find? fun (one : Codecs.Frame) => one.spatial = id
    | none => frames.getLast?
  let some frame := chosen | throw (Stop.codec item)
  return frame

/-- The bytes of an item. -/
def bytes (s : Source) (item : Nat) : Except Stop ByteArray := match s.own.bytes s.around item with
  | .ok data => .ok data
  | .error why => .error (.noData item why)

/-- Which item is the transparency of one: an auxiliary image by a name for it (6.4.5, 6.9.1). -/
def alphaOf? (s : Source) (item : Nat) : Option Nat := (s.own.referring item "auxl").find? fun other =>
  match s.properties? other with
  | some all => (auxiliary? all).any fun type => s.profile.alpha.any (·.toUTF8 == type)
  | none => false

/-- What the numbers of the colors mean where they say nothing: 2 stands for that, and a reader may take the default then (7.3.6.4). -/
def colorsOf (all : List Owned) : Nclx := match nclx? all with
  | none => .unsaid
  | some own =>
    let or (n unsaid : Nat) : Nat := if n = 2 then unsaid else n
    -- Beside a profile the first two are 2, for the profile says them (6.5.5.1).
    { own with primaries := or own.primaries Nclx.unsaid.primaries, transfer := or own.transfer Nclx.unsaid.transfer, «matrix» := or own.matrix Nclx.unsaid.matrix }

/-- The color of an overlay's canvas as samples of an image: red, green, blue and alpha have 16 bits each, and the first three are those of sRGB (6.6.2.2.3). -/
def fillOf (colors : Nclx) (bits : Nat) (isMonochrome : Bool) (own : List Nat) : Array UInt16 × UInt16 :=
  let part (i : Nat) : Rat := (own[i]?.getD 0 : Rat) / 65535
  let alpha := (roundAway (part 3 * ((2 ^ bits : Nat) - 1))).toNat.toUInt16
  let number := if isMonochrome && colors.matrix = 0 then 5 else colors.matrix
  match Luma.samples? number (Luma.weights? number) bits colors.isFull (part 0) (part 1) (part 2) with
  | some (y, cb, cr) => (if isMonochrome then #[y.toUInt16] else #[y.toUInt16, cb.toUInt16, cr.toUInt16], alpha)
  | none => (#[0, 0, 0], alpha)

mutual
/-- The output image of an item without its transparency, so many steps deep: what its codec decodes, or what its operation makes of the images that it refers to, and then its properties (6.3). -/
def output (s : Source) : (steps : Nat) → (item : Nat) → Except Stop Item
  | 0, _ => .error .cycle
  | steps + 1, item => do
    let some info := s.own.infoOf[item]? | throw (.noImage item)
    -- What is protected in a way that nobody here knows is not decoded (10.2.2.2), and an image that MIAF knows is not protected (ISO/IEC 23000-22, 7.2.1.8).
    if info.protection != 0 then throw (.isProtected item)
    let some all := s.properties? item | throw (.unknown item)
    if !areDistinct all then throw (.wrong item)
    let some (width, height) := extents? all | throw (.wrong item)
    if width = 0 || height = 0 then throw (.wrong item)
    if let some why := s.limits.beyond? width height then throw (.limit why)
    let own ← reconstructed s steps item all
    -- `ispe` says the size of the reconstructed image (6.5.3.3).
    if own.image.width != width || own.image.height != height then throw (.wrong item)
    let some image := lie all own.image | throw (.wrong item)
    return { own with image, colors := colorsOf all, profile := profile? all, light := light? all, aspect := (aspect? all).getD (1, 1) }

def reconstructed (s : Source) : (steps : Nat) → (item : Nat) → List Owned → Except Stop Item
  | 0, _, _ => .error .cycle
  | steps + 1, item, all => do
    let type := s.typeOf item
    if type == "av01" then
      -- Without its configuration no decoder starts (6.5.2).
      if (configuration? all).isNone then throw (.wrong item)
      let frame ← frame? s item all (← bytes s item)
      -- Where chroma is, by the property if there is one, and else as the frame says it.
      let image := Image.ofFrame frame
      return { image := { image with chromaPlace? := ((channels? all).bind (·.findSome? (·.place))) <|> image.chromaPlace? }, colors := .unsaid }
    if !s.profile.derived.contains type then throw (.unknown item)
    let inputs := s.own.refersTo item "dimg"
    -- An item has one reference to what it is made of, and no second one (6.6.1).
    if (s.own.references.filter fun one => one.from_ = item && one.type = code "dimg").length != 1 then throw (.wrong item)
    let images ← outputs s steps inputs
    match type with
    | "iden" => match images with
      | [one] => return one
      | _ => throw (.wrong item)
    | "grid" =>
      let body ← bytes s item
      if body[0]?.any (· != 0) then throw (.unknown item)
      let some own := Gen.Iso23008_12.ImageGrid.read language body 0 body.size | throw (.wrong item)
      let (columns, rows) := (own.get Gen.Iso23008_12.ImageGrid.columns_minus_one + 1, own.get Gen.Iso23008_12.ImageGrid.rows_minus_one + 1)
      let (width, height) := (own.get Gen.Iso23008_12.ImageGrid.output_width, own.get Gen.Iso23008_12.ImageGrid.output_height)
      if let some why := s.limits.beyond? width height then throw (.limit why)
      let some image := Image.grid? columns rows width height (images.map (·.image)).toArray | throw (.wrong item)
      return { image, colors := .unsaid }
    | "iovl" =>
      let body ← bytes s item
      if body[0]?.any (· != 0) then throw (.unknown item)
      let some own := Gen.Iso23008_12.ImageOverlay.read language body 0 body.size { numbers := [("reference_count", inputs.length)] } | throw (.wrong item)
      let (width, height) := (own.get Gen.Iso23008_12.ImageOverlay.output_width, own.get Gen.Iso23008_12.ImageOverlay.output_height)
      if let some why := s.limits.beyond? width height then throw (.limit why)
      let some first := images.head? | throw (.wrong item)
      let fill := fillOf (colorsOf all) first.image.bitDepth first.image.isMonochrome ((own.get Gen.Iso23008_12.ImageOverlay.j).map (·.get Gen.Iso23008_12.ImageOverlay.canvas_fill_value))
      let places := (own.get Gen.Iso23008_12.ImageOverlay.i).map fun one => (one.get Gen.Iso23008_12.ImageOverlay.horizontal_offset, one.get Gen.Iso23008_12.ImageOverlay.vertical_offset)
      let some image := Image.overlay? width height fill ((images.map (·.image)).zip places) | throw (.wrong item)
      return { image, colors := .unsaid }
    | "sato" =>
      match Transform.read (← bytes s item) inputs.length with
      | .error .unknown => throw (.unknown item)
      | .error .invalid => throw .invalidFile
      | .ok program =>
        -- The bits of its samples are those of its `pixi` (AVIF 4.2.3.1).
        let some channel := (channels? all).bind (·.head?) | throw (.wrong item)
        if channel.bits = 0 || 16 < channel.bits then throw (.unknown item)
        let bits := channel.bits
        let isFull := (colorsOf all).isFull
        let step : Nat := 2 ^ (bits - 8)
        let range (isChroma : Bool) : Int × Int := if isFull || bits < 8 then (0, (2 ^ bits : Nat) - 1) else ((16 * step : Nat), ((if isChroma then 240 else 235) * step : Nat))
        let some image := program.image? bits range (images.map (·.image)).toArray | throw (.wrong item)
        return { image, colors := .unsaid }
    | _ => throw (.unknown item)

def outputs (s : Source) : (steps : Nat) → (items : List Nat) → Except Stop (List Item)
  | 0, _ => .error .cycle
  | _, [] => .ok []
  | steps + 1, item :: more => do
    let one ← withAlpha s steps item
    return one :: (← outputs s steps more)

/-- An item with its transparency, which is made as large as the image where it has another size (6.9.1). -/
def withAlpha (s : Source) : (steps : Nat) → (item : Nat) → Except Stop Item
  | 0, _ => .error .cycle
  | steps + 1, item => do
    let own ← output s steps item
    match alphaOf? s item with
    | none => return own
    | some other =>
      let alpha ← output s steps other
      let (w, h) := (own.image.width, own.image.height)
      let (aw, ah) := (alpha.image.width, alpha.image.height)
      -- Its chroma counts for nothing (6.9.1). The nearest sample is taken where there are fewer or more.
      let plane := if (aw, ah) = (w, h) then alpha.image.planes.getD 0 default
        else Image.plane w h fun x y => alpha.image.sample 0 ((2 * x + 1) * aw / (2 * w)) ((2 * y + 1) * ah / (2 * h))
      return { own with image := { own.image with alpha? := some (alpha.image.bitDepth, plane) }, isPremultiplied := (s.own.refersTo item "prem").contains other }
end

/-- How deep items can be made of others: each step takes one that was not there before, and `outputs` counts the items of a list, too. -/
def steps (s : Source) : Nat := 4 * (s.own.infos.length + (s.own.references.map (·.to.length)).sum + 4)

/-- The item that is shown: of the group of alternatives with the primary item the first one in its order that can be read, and without such a group the primary item itself
(ISO/IEC 23000-22, 6.6). A primary item is shown also when it says that it is hidden, which it must not (ISO/IEC 23008-12, 6.4.2): all three browsers do it. -/
def shown (s : Source) : Except Stop (Nat × Item) := do
  let some primary := s.own.primary | throw .noPrimary
  let candidates := match s.own.groups.find? fun one => one.type = code "altr" && one.entities.contains primary with
    | some group => if s.profile.hasAlternatives then group.entities else [primary]
    | none => [primary]
  let rec try_ : List Nat → Stop → Except Stop (Nat × Item)
    | [], why => .error why
    | item :: more, _ => match withAlpha s s.steps item with
      | .ok own => .ok (item, own)
      | .error why => if why.isPassedOver then try_ more why else .error why
  try_ candidates (.noImage primary)

end Source

/-! ## Files -/

/-- A file by its boxes: its brands, and the items of its `MetaBox`, which are images when its handler says `pict` (6.2). -/
def source (file : ByteArray) (profile : Profile := .text) (limits : Limits := {}) : Except Stop Source := do
  let all := (fileBoxes file).all
  let some brands := fileType? file all | throw .brand
  -- One with the short box is read as the file that it stands for (ISO/IEC 23008-12, O.1).
  let short := if (first? all "meta").isSome then none else (first? all "mini").bind fun box => (Mini.expand file brands box).map fun file => (file, (fileBoxes file).all)
  let (file, all) := short.getD (file, all)
  let some brands := fileType? file all | throw .brand
  if !brands.has "avif" then throw .brand
  let some own := (first? all "meta").bind (·.meta? file) | throw .noItems
  if own.handler != some (code "pict") then throw .noItems
  return { own, around := { file }, brands, profile, limits }

/-- What a renderer gets from an item (ISO/IEC 23000-22, 6.7): its planes, with what their numbers mean. A profile goes before the numbers of H.273. -/
def Item.picture (own : Item) : Picture where
  width := own.image.width
  height := own.image.height
  planes := own.image.rasterPlanes own.colors.matrix
  alpha := if own.image.alpha?.isNone then .none else if own.isPremultiplied then .premultiplied else .straight
  space := match own.profile with
    | some icc => .profile icc
    | none => .codePoints own.colors.primaries own.colors.transfer
  «matrix» := own.colors.matrix
  isFull := some own.colors.isFull
  -- One side stays as it is, and the other one gets longer.
  display? :=
    let (across, down) := own.aspect
    if across = down || across = 0 || down = 0 then none
    else if down < across then some ((roundAway ((own.image.width * across : Nat) / (down : Rat))).toNat, own.image.height)
    else some (own.image.width, (roundAway ((own.image.height * down : Nat) / (across : Rat))).toNat)
  light? := own.light.map fun (maximum, average) => { maximum := if maximum = 0 then none else some maximum, maximumOfAverages := if average = 0 then none else some average }

/-- The still image of a file. -/
def picture (file : ByteArray) (profile : Profile := .text) (limits : Limits := {}) : Except Stop Picture := do
  return (← (← source file profile limits).shown).2.picture

end Heif
