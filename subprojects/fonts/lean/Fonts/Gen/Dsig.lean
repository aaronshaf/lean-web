-- Written by `fonts-tables gen` from the pages of the OpenType specification, and not by hand.
import Fonts.Gen.Numbers

/-!
# `DSIG`: digital signatures

How the table is stored (the page `dsig` of the OpenType specification). Whether a signature is right is not looked at: that is up
to the host, and no browser does.
-/

namespace Fonts.Dsig

/-- A signature as a PKCS#7 packet. -/
record SignatureBlockFormat1 in "dsig" "Signature Block Format 1" where
  reserved1 : uint16
  reserved2 : uint16
  signatureLength : uint32
  signature : uint8[signatureLength]

/-- A signature. There is one format so far. -/
variants SignatureBlock (format : Nat) by format where
  | 1 => format1 : SignatureBlockFormat1

/-- Where a signature is, and in which format. -/
record SignatureRecord (table : Bytes) in "dsig" "SignatureRecord" where
  format : uint32
  length : uint32
  signatureBlockOffset : Offset32 → SignatureBlock(format) from table

/-- The start of the table. -/
record DsigHeader in "dsig" "DsigHeader" where
  version : uint32
  numSignatures : uint16
  flags : uint16
  signatureRecords : SignatureRecord(here)[numSignatures]

end Fonts.Dsig
