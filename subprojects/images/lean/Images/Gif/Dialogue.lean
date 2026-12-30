import Images.Gen.Gif.Dialogue
import Images.Gif.Encode

/-!
# How a host asks a terminal for GIF (GIF89a appendix G)

An interactive decoder answers the question which screens and printers it has, and is told then where the next file is to go. No file has any of this, and what the text says of it was still being revised.
-/

namespace Images.Gif.Dialogue

/-- A screen or a printer. -/
structure Device where
  isPrinter : Bool := false
  /-- The most columns and rows, in pixels. -/
  width : Nat
  height : Nat
  /-- How many bits a pixel has, so that there are 2 to this many colors at once. -/
  colorBits : Nat
  /-- How many bits each part of a color has in the palette of the hardware, and 0 where there is no such palette. -/
  colorResolution : Nat
deriving Repr, DecidableEq, Inhabited

/-- What a terminal answers. -/
structure Capabilities where
  version : String := "87a"
  /-- Whether data can come with the protocol that corrects errors (`1`), or only as they are, with 8 bits for each byte (`0`). -/
  corrects : Bool
  devices : List Device
deriving Repr, DecidableEq, Inhabited

/-- The answer: `#`, the version and the protocol, and for each device its kind and four numbers in decimal digits. It ends with a carriage return. -/
def Capabilities.write (c : Capabilities) : String :=
  let device (d : Device) : String := ";" ++ ",".intercalate ((if d.isPrinter then "1" else "0") :: [d.width, d.height, d.colorBits, d.colorResolution].map toString)
  "#" ++ c.version ++ ";" ++ (if c.corrects then "1" else "0") ++ String.join (c.devices.map device) ++ "\r"

/-- A number in decimal digits and nothing else. `String.toNat?` takes `3_2`, too. -/
def decimal? (word : String) : Option Nat := if word.isEmpty || word.any (!·.isDigit) then none else word.toNat?

/-- An answer as a host reads it. -/
def Capabilities.read? (answer : String) : Option Capabilities := do
  guard (answer.startsWith "#" && answer.endsWith "\r")
  let inside := ((answer.drop 1).dropEnd 1).toString
  let version :: protocol :: devices := inside.splitOn ";" | none
  let corrects ← match protocol with | "0" => some false | "1" => some true | _ => none
  let devices ← devices.mapM fun own => match (own.splitOn ",").map fun word => decimal? word.trimAscii.toString with
    | [some kind, some width, some height, some colorBits, some colorResolution] => if kind < 2 then some { isPrinter := kind = 1, width, height, colorBits, colorResolution } else none
    | _ => none
  return { version, corrects, devices }

/-- What goes to a terminal for a file: the sequence that says where it is to be shown, and then the file, byte by byte. Blocks for a special purpose stay behind, for they change nothing of what is shown, unless the terminal has
asked for all of them (appendix D). There is nothing for a file that can't be written. -/
def sent (onPrinter : Bool) (s : Stream) (withAll : Bool := false) : Option ByteArray :=
  let s := if withAll then s else { s with blocks := s.blocks.filter (·.kind ≠ .specialPurpose) }
  s.write.map fun file => (if onPrinter then Images.Gen.Gif.onPrinter else Images.Gen.Gif.onScreen) ++ file

/-- What a terminal gets, in front of a file: a question, or where the file is to go, and what is behind it. -/
inductive Order where
  | enquiry
  | show_ (onPrinter : Bool) (file : ByteArray)
deriving Inhabited

def Order.read? (data : ByteArray) : Option Order :=
  let begins (own : ByteArray) : Bool := data.extract 0 own.size = own
  if begins Images.Gen.Gif.enquiry then some .enquiry
  else if begins Images.Gen.Gif.onScreen then some (.show_ false (data.extract Images.Gen.Gif.onScreen.size data.size))
  else if begins Images.Gen.Gif.onPrinter then some (.show_ true (data.extract Images.Gen.Gif.onPrinter.size data.size))
  else none

end Images.Gif.Dialogue
