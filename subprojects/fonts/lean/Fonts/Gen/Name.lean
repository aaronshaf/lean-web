-- Written by `fonts-tables gen` from the pages of the OpenType specification, and not by hand.
import Fonts.Gen.Numbers

/-!
# `name`: strings

How the table is stored (the page `name` of the OpenType specification). Offsets of strings count from the start of the storage.
-/

namespace Fonts.Name

/-- A string: what it is, in which language, and how it is encoded. -/
record NameRecord (storage : Bytes) in "name" "Name records" where
  platformID : uint16
  encodingID : uint16
  languageID : uint16
  nameID : uint16
  length : uint16
  stringOffset : Offset16 → "string" from storage

/-- A language by its tag of BCP 47. The first of them is language 0x8000, and the others follow. -/
record LangTagRecord (storage : Bytes) in "name" "Naming table version 1 (2)" where
  length : uint16
  langTagOffset : Offset16 → "language tag" from storage

/-- The table. Version 1 has names of languages. -/
record NamingTable in "name" "Naming table version 0" without langTagCount langTagRecord,
    "name" "Naming table version 1" where
  version : uint16
  count : uint16
  storageOffset : Offset16 → "storage"
  nameRecord : NameRecord(here.tail storageOffset)[count]
  langTagCount : uint16 if (version ≥ 1)
  langTagRecord "langTagRecord[langTagCount]" : LangTagRecord(here.tail storageOffset)[langTagCount.getD 0] if (version ≥ 1)
  storage "" : "(Variable)" uint8[..]

end Fonts.Name
