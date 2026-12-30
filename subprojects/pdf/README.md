# PDF

PDF documents as browsers show them: the file and its objects, decryption, the stream filters and the decoders PDF adds (CCITT fax, JBIG2, JPEG 2000), fonts, content streams drawn as a display list, annotations and forms, and each browser's viewer as a profile.

**What is here today:** all that ISO 32000-2 says in its tables of the entries that dictionaries have, and a check of a dictionary by its table. No file is read yet.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

- [Spec 070](specs/070-pdf/spec.md) says what it has to do, and which tests hold it to that.
- `lean/Pdf/` is its library, `Pdf`. It may import `Unicode`, `Compression`, `Crypto`, `Fonts`, `Raster` and `Images`, and Lean's own library.
- `spec-data/` is for what it transcribes from a standard and other data (Adobe's CMaps), `tests/` for its own cases and what its suites are expected to do, and `crates/` for its Rust tools, each once there is one.

## The text it is made from

ISO 32000-2 is PDF 2.0. The PDF Association gives it to whoever asks, at <https://pdfa.org/sponsored-standards>, and each copy names the person who got it, so it is not here, and no program can bring it. With a copy of yours:

```
cargo xtask fetch iso32000-2 --from ~/Downloads
cargo xtask build Pdf
cargo xtask full-check --cycle --sub-project pdf
```

Without it everything but this library is built and checked.

## Use it from Lean

How to add lean-web to your project is in the [main README](../../README.md#use-it-from-lean).

**What a dictionary may have.** `Pdf.Gen` has a table for each kind of dictionary, 306 of them, and a definition for each of their 1,712 entries: its types, whether it has to be there and when, the version it came with, its values, and the one that holds when it is not there. `Table.check` says what a table refuses of a dictionary, and `Table.get` gives a value.

```lean
import Pdf.Check
import Pdf.Gen.Tables
open Pdf

/-- What a reader knows of the file around a dictionary: here the object with the number 2 is a page tree, and there is nothing else. -/
def place : Place where
  version := ⟨1, 7⟩
  objects := .of [(2, .dictionary [("Type", .name "Pages"), ("Kids", .array []), ("Count", .integer 0)])]

def catalog : Dictionary := [("Type", .name "Catalog"), ("Pages", .reference 2 0)]

#eval Gen.Catalog.check place catalog
-- []
#eval Gen.Catalog.check place [("Type", .name "Catalog"), ("PageLayout", .integer 1)]
-- [(Pdf.Key.name "Pages", Pdf.Problem.missing), (Pdf.Key.name "PageLayout", Pdf.Problem.kind)]
#eval Gen.Catalog.get place catalog Gen.Catalog.PageLayout
-- some .name "SinglePage"

/-- Whoever has checked a catalog needs no other case for one without a page tree. -/
theorem has_a_page_tree (place : Place) (catalog : Dictionary) (h : Gen.Catalog.check place catalog = []) :
    (Gen.Catalog.Pages.find? place catalog).isSome :=
  (Table.found_iff rfl).mp (Table.required_is_there h (by simp [Gen.Catalog]) rfl)
```

What a page or a field has not itself it can have from the ones above it. Both functions go up through `Parent` for that, and `Place.above` can say which ones they are where `Parent` does not. Some conditions of the text are not in the dictionary, such as whether the document is encrypted. `Place.isSo` answers those, and where nobody has said it nothing is refused.

**What the standard lists.** `Pdf.Gen` has a list for each of 127 other tables: the operators with their operands, the flags with their bits, the characters with their codes in each encoding, the filters, actions and annotations, and what can be in what in the structure of a document.

```lean
import Pdf.Gen.Data.Fonts
import Pdf.Gen.Data.Interaction
import Pdf.Gen.Data.Operators
open Pdf

/-- What stands before an operator, for each of its forms. -/
def operands (name : String) : Option (List (List String)) :=
  (Gen.graphicsStateOperators.find? (·.name == name)).map (·.operands)

#eval operands "cm"
-- some [["a", "b", "c", "d", "e", "f"]]

/-- The names of the flags that an annotation has set, from its entry `F`. -/
def names (flags : Nat) : List String :=
  Gen.annotationFlags.filterMap fun flag => if flags.testBit (flag.bits.1 - 1) then flag.name else none

#eval names 6
-- ["Hidden", "Print"]

#eval (Gen.latinCharacters.find? (·.winAnsi == some 128)).map (·.name)
-- some "Euro"
```

**What the tables do not say yet.** What stands in a cell as a sentence of its own is counted and not read: each entry has the numbers of such sentences in `prose`, 3,962 in all, and so has each row of the other tables, 1,590. `cargo run -p pdf-tables -- read table 29` shows a table with them, from your copy.
