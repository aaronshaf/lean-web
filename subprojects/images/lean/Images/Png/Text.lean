import Images.Png.Color

/-!
# The texts of an image (PNG 3 §11.3.3, §12.9, §13.3, §13.7)

"PNG provides the tEXt, iTXt, and zTXt chunks for storing text strings associated with the image, such as an image description or copyright notice. Keywords
are used to indicate what each text string represents. Any number of such text chunks may appear, and more than one with the same keyword is permitted."
(§11.3.3) So the texts of a datastream are a list.
-/

namespace Images.Png

open Images.Gen.Png

/-! ## Characters -/

/-- Bytes as characters: "Text is interpreted according to the Latin-1 character set [ISO_8859-1]. The text string may contain any Latin-1 character."
(§11.3.3.2) They have the numbers of Unicode's first 256. -/
def fromLatin1 (bytes : ByteArray) : String := String.ofList (bytes.toList.map fun b => Char.ofNat b.toNat)

/-- The bytes of a text, if it has them: "The tEXt and zTXt chunks use the Latin-1 (ISO 8859-1) character encoding, which limits the range of characters that can be
used in these chunks." (§12.9) -/
def toLatin1? (text : String) : Option ByteArray :=
  if text.toList.all (·.toNat < 256) then some ⟨(text.toList.map fun c => c.toNat.toUInt8).toArray⟩ else none

/-! ## The texts of a datastream -/

/-- A text with what it is. -/
structure Text where
  /-- "Keywords shall be spelled exactly as registered, so that decoders can use simple literal comparisons when looking for particular keywords. In particular,
  keywords are considered case-sensitive." (§11.3.3.1) `Keyword.text` has those that the text defines. "Other keywords MAY be defined by any application for private
  or general interest." (§11.3.3.1) -/
  keyword : String
  /-- "If the language tag is empty, the language is unspecified." (§11.3.3.4) "Unlike the keyword, the language tag is case-insensitive." (§11.3.3.4) -/
  language : String := ""
  /-- "The translated keyword, if not empty, should contain a translation of the keyword into the language indicated by the language tag, and applications displaying
  the keyword should display the translated keyword in addition." (§11.3.3.4) -/
  translated : String := ""
  text : String
deriving Repr, DecidableEq

/-- Whether two language tags are the same one. -/
def isSameLanguage (a b : String) : Bool := a.toLower = b.toLower

/-- What a chunk with a text says, and `none` for another one. "The zTXt and tEXt chunks are semantically equivalent, but the zTXt chunk is recommended for storing large blocks of text."
(§11.3.3.3) So both give the same here:
"Decompression of this datastream yields Latin-1 text that is identical to the text that would be stored in an equivalent tEXt chunk." (§11.3.3.3) "For compression
method 0, this datastream is a zlib datastream with deflate compression (see 10.3 Other uses of compression)." (§11.3.3.3)

`utf8` makes characters of the bytes of `iTXt`: "When processing iTXt chunks, decoders should follow UTF-8 decode in Encoding Standard." (§13.7) Without that standard at
hand it takes UTF-8 and nothing else. -/
def textOf? (data : ChunkData) (utf8 : ByteArray → Option String := String.fromUTF8?) (limits : Compression.Limits := {}) : Option Text :=
  match data with
  | .tEXt x => some { keyword := fromLatin1 x.keyword, text := fromLatin1 x.textString }
  | .zTXt x => (inflated x.compressedTextDatastream limits).map fun text => { keyword := fromLatin1 x.keyword, text := fromLatin1 text }
  | .iTXt x => do
    let translated ← utf8 x.translatedKeyword
    let text ← if x.compressionFlag = 0 then utf8 x.text else (inflated x.text limits).bind utf8
    some { keyword := fromLatin1 x.keyword, language := fromLatin1 x.languageTag, translated, text }
  | _ => none

/-- All of the texts: "If practical, PNG decoders should have a way to display to the user all the iTXt, tEXt, and zTXt chunks found in the datastream. Even if the
decoder does not recognize a particular text keyword, the user might be able to understand it." (§13.7) -/
def Reading.texts (r : Reading) (utf8 : ByteArray → Option String := String.fromUTF8?) (limits : Compression.Limits := {}) : List Text :=
  r.chunks.toList.filterMap (textOf? · utf8 limits)

/-- The first text with a keyword. -/
def Reading.text? (r : Reading) (keyword : String) : Option String := (r.texts.find? (·.keyword = keyword)).map (·.text)

/-! ## Showing a text (§13.3, §13.7) -/

/-- A number with three octal digits. -/
def octal (n : Nat) : String := String.ofList [Nat.digitChar (n / 64 % 8), Nat.digitChar (n / 8 % 8), Nat.digitChar (n % 8)]

/-- A text as lines that can be shown. "Even though encoders are recommended to represent newlines as linefeed (hexadecimal 0A), it is recommended that decoders not
rely on this; it is best to recognize all the common newline combinations (CR, LF, and CR-LF) and display each as a single newline. TAB can be expanded to the proper
number of spaces needed to arrive at a column multiple of 8." (§13.7) "Some byte values may be interpreted by the decoding system as control characters; for security, decoders running on
such systems should not display these control characters." (§13.7) "Characters should be only displayed if they are printable characters on the decoding system." (§13.7) Of the characters of
these texts that is every other one.

"It is possible that if the decoder displays such text without filtering out control characters, especially the ESC (escape) character, certain systems or terminals
could behave in undesirable and insecure ways. It is recommended that decoders filter out control characters to avoid this risk; see 13.7 Text chunk processing."
(§13.3) "Some can be safely displayed (e.g., TAB, FF, and CR, hexadecimal 09, 0C, and 0D, respectively), but others, especially the ESC character (hexadecimal 1B), could pose
a security hazard (because unexpected actions may be taken by display hardware or software). Decoders should not attempt to directly display any non-Latin-1 characters (except for newline
and perhaps TAB, FF, CR) encountered in a tEXt or zTXt chunk. Instead, they should be ignored or displayed in a visible notation such as "\nnn"." (§13.7) They are shown so here, those from
00 to 1F and from 7F to 9F, except for a form feed, which ends a line. "Decoders should be prepared to display text chunks that contain any number of printing characters between newline
characters, even though it is recommended that encoders avoid creating lines in excess of 79 characters." (§13.7) So a line has any length. -/
def shownLines (text : String) : List String := go text.toList []
where
  /-- `line` is what stands in the line so far, from its end to its beginning. -/
  go : List Char → (line : List Char) → List String
    | [], line => [.ofList line.reverse]
    | '\r' :: '\n' :: rest, line | '\r' :: rest, line | '\n' :: rest, line | '\x0c' :: rest, line => .ofList line.reverse :: go rest []
    | '\t' :: rest, line => go rest (List.replicate (8 - line.length % 8) ' ' ++ line)
    | c :: rest, line =>
      if c.toNat < 0x20 || 0x7F ≤ c.toNat && c.toNat < 0xA0 then go rest (("\\" ++ octal c.toNat).toList.reverse ++ line) else go rest (c :: line)

/-! ## Making a chunk (§12.9) -/

/-- What is not as an encoder should write it. -/
inductive Advice where
  /-- "A nonempty keyword shall be provided for each text chunk." (§12.9) "If a user-supplied keyword is used, encoders should check that it meets the restrictions on
  keywords." (§12.9) -/
  | keyword
  /-- "Newlines in the text string should be represented by a single linefeed character (decimal 10)." (§11.3.3.2) "In the text, a newline should be represented by a
  single linefeed character (hexadecimal 0A)." (§11.3.3.4) -/
  | newline
  /-- "The remaining control characters (01-09, 0B-1F, 7F-9F) are discouraged in both the translated keyword and text." (§11.3.3.4) "Characters other than those defined in
  Latin-1 plus the linefeed character have no defined meaning in tEXt chunks." (§11.3.3.2) "There are also tEXt and zTXt chunks, whose content is restricted to the printable Latin-1
  character set plus U+000A LINE FEED (LF)." (§11.3.3.1) "In UTF-8 there is a difference between the characters 80-9F (which are discouraged) and the bytes 80-9F (which are often
  necessary)." (§11.3.3.4) They are characters here. -/
  | control
  /-- "Encoders should discourage the creation of single lines of text longer than 79 Unicode code points, in order to facilitate easy reading." (§12.9) -/
  | longLine
  /-- "It is recommended that text items less than 1024 bytes in size should be output using uncompressed text chunks. It is recommended that the basic title and author
  keywords be output using uncompressed text chunks." (§12.9) -/
  | compression
deriving Repr, DecidableEq

/-- Whether a line of a text has more than 79 characters. `length` of them stand before the rest of the first one. -/
def hasLongLine : List Char → (length : Nat) → Bool
  | [], length => 79 < length
  | '\n' :: rest, length => 79 < length || hasLongLine rest 0
  | _ :: rest, length => hasLongLine rest (length + 1)

/-- What an encoder should say of a text before it writes it, compressed or not. -/
def Text.advice (t : Text) (isCompressed : Bool) : List Advice :=
  let isControl (c : Char) := c.toNat < 0x20 && c != '\n' || 0x7F ≤ c.toNat && c.toNat < 0xA0
  let advise (is : Bool) (advice : Advice) := if is then [advice] else []
  let isBasic := t.keyword = Keyword.title.text || t.keyword = Keyword.author.text
  let size := t.text.utf8ByteSize
  advise (!(toLatin1? t.keyword).any fun bytes => 1 ≤ bytes.size && bytes.size ≤ 79 && isName bytes) .keyword ++
    advise (t.text.toList.contains '\r') .newline ++
    advise ((t.translated.toList ++ t.text.toList).any fun c => isControl c && c != '\r') .control ++
    advise (hasLongLine t.text.toList 0) .longLine ++
    advise (if isCompressed then size < 1024 || isBasic else 1024 ≤ size) .compression

/-- The chunk for a text, not compressed. "Encoders should prefer iTXt to tEXt and zTXt chunks, in order to allow a wide range of characters without data loss." (§12.9)
"There is an option to compress text strings in the iTXt chunk. iTXt is recommended for all text strings, as it supports Unicode." (§11.3.3.1) "Text containing characters outside the
repertoire of ISO/IEC 8859-1 should be encoded using the iTXt chunk." (§11.3.3.2) "For uncompressed text, encoders shall set the compression method to 0" (§11.3.3.4). "When
creating iTXt chunks, encoders should follow UTF-8 encode in Encoding Standard." (§12.9) "Encoders must convert characters that use local legacy character encodings to the appropriate
encoding when storing text." (§12.9) A string of Lean has nothing else than what UTF-8 encodes. `none` when the keyword has other characters. -/
def Text.chunk? (t : Text) : Option ChunkData := do
  let keyword ← toLatin1? t.keyword
  let languageTag ← toLatin1? t.language
  some (.iTXt { keyword, compressionFlag := 0, compressionMethod := 0, languageTag, translatedKeyword := t.translated.toUTF8, text := t.text.toUTF8 })

end Images.Png
