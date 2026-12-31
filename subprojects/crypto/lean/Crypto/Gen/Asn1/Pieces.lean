import Crypto.Asn1.Lexical

/-!
# What the texts write in ASN.1 itself, for everybody to use

Written by `asn1-gen` from the texts, as items (see X.680, 12). Not a file to change.
-/

namespace Crypto.Asn1.Gen

/-- The type whose values are the notation for numbers of REAL (see X.680, 21.5). -/
def associatedReal : List Item := [
  .name "SEQUENCE", .sign "{",
  .name "mantissa", .name "INTEGER", .sign ",",
  .name "base", .name "INTEGER", .sign "(", .number "2", .sign "|", .number "10", .sign ")", .sign ",",
  .name "exponent", .name "INTEGER",
  .sign "}"]

/-- The type whose values are the notation for EMBEDDED PDV (see X.680, 36.5). -/
def associatedEmbeddedPdv : List Item := [
  .name "SEQUENCE", .sign "{",
  .name "identification", .name "CHOICE", .sign "{",
  .name "syntaxes", .name "SEQUENCE", .sign "{",
  .name "abstract", .name "OBJECT", .name "IDENTIFIER", .sign ",",
  .name "transfer", .name "OBJECT", .name "IDENTIFIER", .sign "}",
  .sign ",",
  .name "syntax", .name "OBJECT", .name "IDENTIFIER",
  .sign ",",
  .name "presentation-context-id", .name "INTEGER",
  .sign ",",
  .name "context-negotiation", .name "SEQUENCE", .sign "{",
  .name "presentation-context-id", .name "INTEGER", .sign ",",
  .name "transfer-syntax", .name "OBJECT", .name "IDENTIFIER", .sign "}",
  .sign ",",
  .name "transfer-syntax", .name "OBJECT", .name "IDENTIFIER",
  .sign ",",
  .name "fixed", .name "NULL",
  .sign "}", .sign ",",
  .name "data-value-descriptor", .name "ObjectDescriptor", .name "OPTIONAL",
  .sign ",",
  .name "data-value", .name "OCTET", .name "STRING", .sign "}",
  .sign "(", .name "WITH", .name "COMPONENTS", .sign "{",
  .sign "...", .sign ",",
  .name "data-value-descriptor", .name "ABSENT", .sign "}", .sign ")"]

/-- The type whose values are the notation for EXTERNAL (see X.680, 37.5). -/
def associatedExternal : List Item := [
  .name "SEQUENCE", .sign "{",
  .name "identification", .name "CHOICE", .sign "{",
  .name "syntaxes", .name "SEQUENCE", .sign "{",
  .name "abstract", .name "OBJECT", .name "IDENTIFIER", .sign ",",
  .name "transfer", .name "OBJECT", .name "IDENTIFIER", .sign "}",
  .sign ",",
  .name "syntax", .name "OBJECT", .name "IDENTIFIER",
  .sign ",",
  .name "presentation-context-id", .name "INTEGER",
  .sign ",",
  .name "context-negotiation", .name "SEQUENCE", .sign "{",
  .name "presentation-context-id", .name "INTEGER", .sign ",",
  .name "transfer-syntax", .name "OBJECT", .name "IDENTIFIER", .sign "}",
  .sign ",",
  .name "transfer-syntax", .name "OBJECT", .name "IDENTIFIER",
  .sign ",",
  .name "fixed", .name "NULL",
  .sign "}", .sign ",",
  .name "data-value-descriptor", .name "ObjectDescriptor", .name "OPTIONAL",
  .sign ",",
  .name "data-value", .name "OCTET", .name "STRING", .sign "}",
  .sign "(", .name "WITH", .name "COMPONENTS", .sign "{",
  .sign "...", .sign ",",
  .name "identification", .sign "(", .name "WITH", .name "COMPONENTS", .sign "{",
  .sign "...", .sign ",",
  .name "syntaxes", .name "ABSENT", .sign ",",
  .name "transfer-syntax", .name "ABSENT", .sign ",",
  .name "fixed", .name "ABSENT", .sign "}", .sign ")", .sign "}", .sign ")"]

/-- DATE as a subtype of TIME (see X.680, 38.4.1). -/
def date : List Item := [
  .name "DATE", .sign "::=", .sign "[", .name "UNIVERSAL", .number "31", .sign "]", .name "IMPLICIT", .name "TIME",
  .sign "(", .name "SETTINGS", .settings [setting "Basic" "Date", setting "Date" "YMD", setting "Year" "Basic"], .sign ")"]

/-- TIME-OF-DAY as a subtype of TIME (see X.680, 38.4.2). -/
def timeOfDay : List Item := [
  .name "TIME-OF-DAY", .sign "::=", .sign "[", .name "UNIVERSAL", .number "32", .sign "]", .name "IMPLICIT", .name "TIME",
  .sign "(", .name "SETTINGS", .settings [setting "Basic" "Time", setting "Time" "HMS", setting "Local-or-UTC" "L"], .sign ")"]

/-- DATE-TIME as a subtype of TIME (see X.680, 38.4.3). -/
def dateTime : List Item := [
  .name "DATE-TIME", .sign "::=", .sign "[", .name "UNIVERSAL", .number "33", .sign "]", .name "IMPLICIT", .name "TIME",
  .sign "(", .name "SETTINGS", .settings [setting "Basic" "Date-Time", setting "Date" "YMD", setting "Year" "Basic", setting "Time" "HMS", setting "Local-or-UTC" "L"], .sign ")"]

/-- DURATION as a subtype of TIME (see X.680, 38.4.4). -/
def duration : List Item := [
  .name "DURATION", .sign "::=", .sign "[", .name "UNIVERSAL", .number "34", .sign "]", .name "IMPLICIT", .name "TIME",
  .sign "(", .name "SETTINGS", .settings [setting "Basic" "Interval", setting "Interval-type" "D"], .sign ")"]

/-- The type through which constraints reach the parts of a duration (see X.680, 38.4.4.2). -/
def durationEquivalent : List Item := [
  .name "DURATION-EQUIVALENT", .sign "::=", .name "SEQUENCE", .sign "{",
  .name "years", .name "INTEGER", .sign "(", .number "0", .sign "..", .name "MAX", .sign ")", .name "OPTIONAL", .sign ",",
  .name "months", .name "INTEGER", .sign "(", .number "0", .sign "..", .name "MAX", .sign ")", .name "OPTIONAL", .sign ",",
  .name "weeks", .name "INTEGER", .sign "(", .number "0", .sign "..", .name "MAX", .sign ")", .name "OPTIONAL", .sign ",",
  .name "days", .name "INTEGER", .sign "(", .number "0", .sign "..", .name "MAX", .sign ")", .name "OPTIONAL", .sign ",",
  .name "hours", .name "INTEGER", .sign "(", .number "0", .sign "..", .name "MAX", .sign ")", .name "OPTIONAL", .sign ",",
  .name "minutes", .name "INTEGER", .sign "(", .number "0", .sign "..", .name "MAX", .sign ")", .name "OPTIONAL", .sign ",",
  .name "seconds", .name "INTEGER", .sign "(", .number "0", .sign "..", .name "MAX", .sign ")", .name "OPTIONAL", .sign ",",
  .name "fractional-part", .name "SEQUENCE", .sign "{",
  .name "number-of-digits", .name "INTEGER", .sign "(", .number "1", .sign "..", .name "MAX", .sign ")", .sign ",",
  .name "fractional-value", .name "INTEGER", .sign "(", .number "0", .sign "..", .name "MAX", .sign ")", .sign "}", .name "OPTIONAL", .sign "}"]

/-- The object identifier, the resource identifier and the descriptor of NumericString (see X.680, 41.3). -/
def numericStringNames : List Item := [
  .sign "{", .name "joint-iso-itu-t", .name "asn1", .sign "(", .number "1", .sign ")", .name "specification", .sign "(", .number "0", .sign ")", .name "characterStrings", .sign "(", .number "1", .sign ")", .name "numericString", .sign "(", .number "0", .sign ")", .sign "}",
  .labels [label "Joint-ISO-ITU-T", label "ASN.1", label "Specification", label "Character_Strings", label "Numeric_String"],
  .quoted "NumericString character abstract syntax"]

/-- The object identifier, the resource identifier and the descriptor of PrintableString (see X.680, 41.5). -/
def printableStringNames : List Item := [
  .sign "{", .name "joint-iso-itu-t", .name "asn1", .sign "(", .number "1", .sign ")", .name "specification", .sign "(", .number "0", .sign ")", .name "characterStrings", .sign "(", .number "1", .sign ")", .name "printableString", .sign "(", .number "1", .sign ")", .sign "}",
  .labels [label "Joint-ISO-ITU-T", label "ASN.1", label "Specification", label "Character_Strings", label "Printable_String"],
  .quoted "PrintableString character abstract syntax"]

/-- How the module of all characters begins (see X.680, 42.1.1). -/
def characterModule : List Item := [
  .name "ASN1-CHARACTER-MODULE", .sign "{", .name "joint-iso-itu-t", .name "asn1", .sign "(", .number "1", .sign ")", .name "specification", .sign "(", .number "0", .sign ")", .name "modules", .sign "(", .number "0", .sign ")", .name "iso10646", .sign "(", .number "0", .sign ")", .sign "}",
  .labels [label "Joint-ISO-ITU-T", label "ASN.1", label "Specification", label "Modules", label "ISO_10646"],
  .name "DEFINITIONS", .sign "::=", .name "BEGIN",
  .name "nul", .name "IA5String", .sign "::=", .sign "{", .number "0", .sign ",", .number "0", .sign "}",
  .name "soh", .name "IA5String", .sign "::=", .sign "{", .number "0", .sign ",", .number "1", .sign "}",
  .name "stx", .name "IA5String", .sign "::=", .sign "{", .number "0", .sign ",", .number "2", .sign "}",
  .name "etx", .name "IA5String", .sign "::=", .sign "{", .number "0", .sign ",", .number "3", .sign "}",
  .name "eot", .name "IA5String", .sign "::=", .sign "{", .number "0", .sign ",", .number "4", .sign "}",
  .name "enq", .name "IA5String", .sign "::=", .sign "{", .number "0", .sign ",", .number "5", .sign "}",
  .name "ack", .name "IA5String", .sign "::=", .sign "{", .number "0", .sign ",", .number "6", .sign "}",
  .name "bel", .name "IA5String", .sign "::=", .sign "{", .number "0", .sign ",", .number "7", .sign "}",
  .name "bs", .name "IA5String", .sign "::=", .sign "{", .number "0", .sign ",", .number "8", .sign "}",
  .name "ht", .name "IA5String", .sign "::=", .sign "{", .number "0", .sign ",", .number "9", .sign "}",
  .name "lf", .name "IA5String", .sign "::=", .sign "{", .number "0", .sign ",", .number "10", .sign "}",
  .name "vt", .name "IA5String", .sign "::=", .sign "{", .number "0", .sign ",", .number "11", .sign "}",
  .name "ff", .name "IA5String", .sign "::=", .sign "{", .number "0", .sign ",", .number "12", .sign "}",
  .name "cr", .name "IA5String", .sign "::=", .sign "{", .number "0", .sign ",", .number "13", .sign "}",
  .name "so", .name "IA5String", .sign "::=", .sign "{", .number "0", .sign ",", .number "14", .sign "}",
  .name "si", .name "IA5String", .sign "::=", .sign "{", .number "0", .sign ",", .number "15", .sign "}",
  .name "dle", .name "IA5String", .sign "::=", .sign "{", .number "1", .sign ",", .number "0", .sign "}",
  .name "dc1", .name "IA5String", .sign "::=", .sign "{", .number "1", .sign ",", .number "1", .sign "}",
  .name "dc2", .name "IA5String", .sign "::=", .sign "{", .number "1", .sign ",", .number "2", .sign "}",
  .name "dc3", .name "IA5String", .sign "::=", .sign "{", .number "1", .sign ",", .number "3", .sign "}",
  .name "dc4", .name "IA5String", .sign "::=", .sign "{", .number "1", .sign ",", .number "4", .sign "}",
  .name "nak", .name "IA5String", .sign "::=", .sign "{", .number "1", .sign ",", .number "5", .sign "}",
  .name "syn", .name "IA5String", .sign "::=", .sign "{", .number "1", .sign ",", .number "6", .sign "}",
  .name "etb", .name "IA5String", .sign "::=", .sign "{", .number "1", .sign ",", .number "7", .sign "}",
  .name "can", .name "IA5String", .sign "::=", .sign "{", .number "1", .sign ",", .number "8", .sign "}",
  .name "em", .name "IA5String", .sign "::=", .sign "{", .number "1", .sign ",", .number "9", .sign "}",
  .name "sub", .name "IA5String", .sign "::=", .sign "{", .number "1", .sign ",", .number "10", .sign "}",
  .name "esc", .name "IA5String", .sign "::=", .sign "{", .number "1", .sign ",", .number "11", .sign "}",
  .name "is4", .name "IA5String", .sign "::=", .sign "{", .number "1", .sign ",", .number "12", .sign "}",
  .name "is3", .name "IA5String", .sign "::=", .sign "{", .number "1", .sign ",", .number "13", .sign "}",
  .name "is2", .name "IA5String", .sign "::=", .sign "{", .number "1", .sign ",", .number "14", .sign "}",
  .name "is1", .name "IA5String", .sign "::=", .sign "{", .number "1", .sign ",", .number "15", .sign "}",
  .name "del", .name "IA5String", .sign "::=", .sign "{", .number "7", .sign ",", .number "15", .sign "}"]

/-- The three levels of the module of all characters (see X.680, 42.1.4). -/
def characterLevels : List Item := [
  .name "Level1", .sign "::=", .name "BMPString", .sign "(", .name "FROM", .sign "(", .name "BMPString", .sign "(", .name "SIZE", .sign "(", .number "1", .sign ")", .sign ")", .name "EXCEPT", .name "CombiningCharacters", .sign ")", .sign ")",
  .name "Level2", .sign "::=", .name "BMPString", .sign "(", .name "FROM", .sign "(", .name "BMPString", .sign "(", .name "SIZE", .sign "(", .number "1", .sign ")", .sign ")", .name "EXCEPT", .name "CombiningCharactersType-2", .sign ")", .sign ")",
  .name "Level3", .sign "::=", .name "BMPString"]

/-- The type whose values are the notation for CHARACTER STRING (see X.680, 44.5). -/
def associatedCharacterString : List Item := [
  .name "SEQUENCE", .sign "{",
  .name "identification", .name "CHOICE", .sign "{",
  .name "syntaxes", .name "SEQUENCE", .sign "{",
  .name "abstract", .name "OBJECT", .name "IDENTIFIER", .sign ",",
  .name "transfer", .name "OBJECT", .name "IDENTIFIER", .sign "}",
  .sign ",",
  .name "syntax", .name "OBJECT", .name "IDENTIFIER",
  .sign ",",
  .name "presentation-context-id", .name "INTEGER",
  .sign ",",
  .name "context-negotiation", .name "SEQUENCE", .sign "{",
  .name "presentation-context-id", .name "INTEGER", .sign ",",
  .name "transfer-syntax", .name "OBJECT", .name "IDENTIFIER", .sign "}",
  .sign ",",
  .name "transfer-syntax", .name "OBJECT", .name "IDENTIFIER",
  .sign ",",
  .name "fixed", .name "NULL",
  .sign "}", .sign ",",
  .name "data-value-descriptor", .name "ObjectDescriptor", .name "OPTIONAL",
  .sign ",",
  .name "string-value", .name "OCTET", .name "STRING", .sign "}",
  .sign "(", .name "WITH", .name "COMPONENTS", .sign "{",
  .sign "...", .sign ",",
  .name "data-value-descriptor", .name "ABSENT", .sign "}", .sign ")"]

/-- GeneralizedTime by its tag and the strings that it consists of (see X.680, 46.3). -/
def generalizedTime : List Item := [
  .name "GeneralizedTime", .sign "::=", .sign "[", .name "UNIVERSAL", .number "24", .sign "]", .name "IMPLICIT", .name "VisibleString"]

/-- UTCTime by its tag and the strings that it consists of (see X.680, 47.3). -/
def utcTime : List Item := [
  .name "UTCTime", .sign "::=", .sign "[", .name "UNIVERSAL", .number "23", .sign "]", .name "IMPLICIT", .name "VisibleString"]

/-- ObjectDescriptor by its tag and the strings that it consists of (see X.680, 48.3). -/
def objectDescriptor : List Item := [
  .name "ObjectDescriptor", .sign "::=", .sign "[", .name "UNIVERSAL", .number "7", .sign "]", .name "IMPLICIT", .name "GraphicString"]

/-- The module of the defined time types (see X.680, B.2). -/
def definedTimeTypes : List Item := [
  .name "DefinedTimeTypes", .sign "{", .name "joint-iso-itu-t", .name "asn1", .sign "(", .number "1", .sign ")", .name "specification", .sign "(", .number "0", .sign ")", .name "modules", .sign "(", .number "0", .sign ")", .name "defined-types-module", .sign "(", .number "3", .sign ")", .sign "}",
  .name "DEFINITIONS", .name "AUTOMATIC", .name "TAGS", .sign "::=", .name "BEGIN",
  .name "EXPORTS", .name "ALL", .sign ";",
  .name "CENTURY", .sign "::=", .name "TIME", .sign "(", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Date", setting "Date" "C", setting "Year" "Basic"], .sign ")", .sign "|",
  .sign "(", .name "SETTINGS", .settings [setting "Basic" "Date", setting "Date" "C", setting "Year" "Proleptic"], .sign ")", .sign ")",
  .name "ANY-CENTURY", .sign "::=", .name "TIME", .sign "(", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Date", setting "Date" "C", setting "Year" "Negative"], .sign ")", .sign "|",
  .sign "(", .name "SETTINGS", .settings [setting "Basic" "Date", setting "Date" "C", setting "Year" "L5"], .sign ")", .sign ")",
  .name "YEAR", .sign "::=", .name "TIME", .sign "(", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Date", setting "Date" "Y", setting "Year" "Basic"], .sign ")", .sign "|",
  .sign "(", .name "SETTINGS", .settings [setting "Basic" "Date", setting "Date" "Y", setting "Year" "Proleptic"], .sign ")", .sign ")",
  .name "ANY-YEAR", .sign "::=", .name "TIME", .sign "(", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Date", setting "Date" "Y", setting "Year" "Negative"], .sign ")", .sign "|",
  .sign "(", .name "SETTINGS", .settings [setting "Basic" "Date", setting "Date" "Y", setting "Year" "L5"], .sign ")", .sign ")",
  .name "YEAR-MONTH", .sign "::=", .name "TIME", .sign "(", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Date", setting "Date" "YM", setting "Year" "Basic"], .sign ")", .sign "|",
  .sign "(", .name "SETTINGS", .settings [setting "Basic" "Date", setting "Date" "YM", setting "Year" "Proleptic"], .sign ")", .sign ")",
  .name "ANY-YEAR-MONTH", .sign "::=", .name "TIME", .sign "(", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Date", setting "Date" "YM", setting "Year" "Negative"], .sign ")", .sign "|",
  .sign "(", .name "SETTINGS", .settings [setting "Basic" "Date", setting "Date" "YM", setting "Year" "L5"], .sign ")", .sign ")",
  .name "YEAR-MONTH-DAY", .sign "::=", .name "TIME", .sign "(", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Date", setting "Date" "YMD", setting "Year" "Basic"], .sign ")", .sign "|",
  .sign "(", .name "SETTINGS", .settings [setting "Basic" "Date", setting "Date" "YMD", setting "Year" "Proleptic"], .sign ")", .sign ")",
  .name "ANY-YEAR-MONTH-DAY", .sign "::=", .name "TIME", .sign "(", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Date", setting "Date" "YMD", setting "Year" "Negative"], .sign ")", .sign "|",
  .sign "(", .name "SETTINGS", .settings [setting "Basic" "Date", setting "Date" "YMD", setting "Year" "L5"], .sign ")", .sign ")",
  .name "YEAR-WEEK", .sign "::=", .name "TIME", .sign "(", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Date", setting "Date" "YW", setting "Year" "Basic"], .sign ")", .sign "|",
  .sign "(", .name "SETTINGS", .settings [setting "Basic" "Date", setting "Date" "YW", setting "Year" "Proleptic"], .sign ")", .sign ")",
  .name "ANY-YEAR-WEEK", .sign "::=", .name "TIME", .sign "(", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Date", setting "Date" "YW", setting "Year" "Negative"], .sign ")", .sign "|",
  .sign "(", .name "SETTINGS", .settings [setting "Basic" "Date", setting "Date" "YW", setting "Year" "L5"], .sign ")", .sign ")",
  .name "YEAR-WEEK-DAY", .sign "::=", .name "TIME", .sign "(", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Date", setting "Date" "YWD", setting "Year" "Basic"], .sign ")", .sign "|",
  .sign "(", .name "SETTINGS", .settings [setting "Basic" "Date", setting "Date" "YWD", setting "Year" "Proleptic"], .sign ")", .sign ")",
  .name "ANY-YEAR-WEEK-DAY", .sign "::=", .name "TIME", .sign "(", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Date", setting "Date" "YWD", setting "Year" "Negative"], .sign ")", .sign "|",
  .sign "(", .name "SETTINGS", .settings [setting "Basic" "Date", setting "Date" "YWD", setting "Year" "L5"], .sign ")", .sign ")",
  .name "HOURS", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Time", setting "Time" "H", setting "Local-or-UTC" "L"], .sign ")",
  .name "HOURS-UTC", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Time", setting "Time" "H", setting "Local-or-UTC" "Z"], .sign ")",
  .name "HOURS-AND-DIFF", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Time", setting "Time" "H", setting "Local-or-UTC" "LD"], .sign ")",
  .name "MINUTES", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Time", setting "Time" "HM", setting "Local-or-UTC" "L"], .sign ")",
  .name "MINUTES-UTC", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Time", setting "Time" "HM", setting "Local-or-UTC" "Z"], .sign ")",
  .name "MINUTES-AND-DIFF", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Time", setting "Time" "HM", setting "Local-or-UTC" "LD"], .sign ")",
  .name "SECONDS", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Time", setting "Time" "HMS", setting "Local-or-UTC" "L"], .sign ")",
  .name "SECONDS-UTC", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Time", setting "Time" "HMS", setting "Local-or-UTC" "Z"], .sign ")",
  .name "SECONDS-AND-DIFF", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Time", setting "Time" "HMS", setting "Local-or-UTC" "LD"], .sign ")",
  .name "HOURS-AND-FRACTION", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Time", setting "Time" "HF3", setting "Local-or-UTC" "L"], .sign ")",
  .name "HOURS-UTC-AND-FRACTION", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Time", setting "Time" "HF3", setting "Local-or-UTC" "Z"], .sign ")",
  .name "HOURS-AND-DIFF-AND-FRACTION", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Time", setting "Time" "HF3", setting "Local-or-UTC" "LD"], .sign ")",
  .name "MINUTES-AND-FRACTION", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Time", setting "Time" "HMF3", setting "Local-or-UTC" "L"], .sign ")",
  .name "MINUTES-UTC-AND-FRACTION", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Time", setting "Time" "HMF3", setting "Local-or-UTC" "Z"], .sign ")",
  .name "MINUTES-AND-DIFF-AND-FRACTION", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Time", setting "Time" "HMF3", setting "Local-or-UTC" "LD"], .sign ")",
  .name "SECONDS-AND-FRACTION", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Time", setting "Time" "HMSF3", setting "Local-or-UTC" "L"], .sign ")",
  .name "SECONDS-UTC-AND-FRACTION", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Time", setting "Time" "HMSF3", setting "Local-or-UTC" "Z"], .sign ")",
  .name "SECONDS-AND-DIFF-AND-FRACTION", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Time", setting "Time" "HMSF3", setting "Local-or-UTC" "LD"], .sign ")",
  .name "START-END-DATE-INTERVAL", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Interval", setting "Interval-type" "SE", setting "SE-point" "Date"], .sign ")",
  .name "START-END-TIME-INTERVAL", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Interval", setting "Interval-type" "SE", setting "SE-point" "Time"], .sign ")",
  .name "START-END-DATE-TIME-INTERVAL", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Interval", setting "Interval-type" "SE", setting "SE-point" "Date-Time"], .sign ")",
  .name "START-DATE-DURATION-INTERVAL", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Interval", setting "Interval-type" "SD", setting "SE-point" "Date"], .sign ")",
  .name "START-TIME-DURATION-INTERVAL", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Interval", setting "Interval-type" "SD", setting "SE-point" "Time"], .sign ")",
  .name "START-DATE-TIME-DURATION-INTERVAL", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Interval", setting "Interval-type" "SD", setting "SE-point" "Date-Time"], .sign ")",
  .name "DURATION-END-DATE-INTERVAL", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Interval", setting "Interval-type" "DE", setting "SE-point" "Date"], .sign ")",
  .name "DURATION-END-TIME-INTERVAL", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Interval", setting "Interval-type" "DE", setting "SE-point" "Time"], .sign ")",
  .name "DURATION-END-DATE-TIME-INTERVAL", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Interval", setting "Interval-type" "DE", setting "SE-point" "Date-Time"], .sign ")",
  .name "REC-START-END-DATE-INTERVAL", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Rec-Interval", setting "Interval-type" "SE", setting "SE-point" "Date"], .sign ")",
  .name "REC-START-END-TIME-INTERVAL", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Rec-Interval", setting "Interval-type" "SE", setting "SE-point" "Time"], .sign ")",
  .name "REC-START-END-DATE-TIME-INTERVAL", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Rec-Interval", setting "Interval-type" "SE", setting "SE-point" "Date-Time"], .sign ")",
  .name "REC-DURATION-INTERVAL", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Rec-Interval", setting "Interval-type" "D"], .sign ")",
  .name "REC-START-DATE-DURATION-INTERVAL", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Rec-Interval", setting "Interval-type" "SD", setting "SE-point" "Date"], .sign ")",
  .name "REC-START-TIME-DURATION-INTERVAL", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Rec-Interval", setting "Interval-type" "SD", setting "SE-point" "Time"], .sign ")",
  .name "REC-START-DATE-TIME-DURATION-INTERVAL", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Rec-Interval", setting "Interval-type" "SD", setting "SE-point" "Date-Time"], .sign ")",
  .name "REC-DURATION-END-DATE-INTERVAL", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Rec-Interval", setting "Interval-type" "DE", setting "SE-point" "Date"], .sign ")",
  .name "REC-DURATION-END-TIME-INTERVAL", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Rec-Interval", setting "Interval-type" "DE", setting "SE-point" "Time"], .sign ")",
  .name "REC-DURATION-END-DATE-TIME-INTERVAL", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Basic" "Rec-Interval", setting "Interval-type" "DE", setting "SE-point" "Date-Time"], .sign ")",
  .name "CENTURY-SUBSET", .sign "::=", .name "TIME", .sign "(", .sign "(", .name "SETTINGS", .settings [setting "Date" "C", setting "Year" "Basic"], .sign ")", .sign "|",
  .sign "(", .name "SETTINGS", .settings [setting "Date" "C", setting "Year" "Proleptic"], .sign ")", .sign ")",
  .name "ANY-CENTURY-SUBSET", .sign "::=", .name "TIME", .sign "(", .sign "(", .name "SETTINGS", .settings [setting "Date" "C", setting "Year" "Negative"], .sign ")", .sign "|",
  .sign "(", .name "SETTINGS", .settings [setting "Date" "C", setting "Year" "L5"], .sign ")", .sign ")",
  .name "YEAR-SUBSET", .sign "::=", .name "TIME", .sign "(", .sign "(", .name "SETTINGS", .settings [setting "Date" "Y", setting "Year" "Basic"], .sign ")", .sign "|",
  .sign "(", .name "SETTINGS", .settings [setting "Date" "Y", setting "Year" "Proleptic"], .sign ")", .sign ")",
  .name "ANY-YEAR-SUBSET", .sign "::=", .name "TIME", .sign "(", .sign "(", .name "SETTINGS", .settings [setting "Date" "Y", setting "Year" "Negative"], .sign ")", .sign "|",
  .sign "(", .name "SETTINGS", .settings [setting "Date" "Y", setting "Year" "L5"], .sign ")", .sign ")",
  .name "YEAR-MONTH-SUBSET", .sign "::=", .name "TIME", .sign "(", .sign "(", .name "SETTINGS", .settings [setting "Date" "YM", setting "Year" "Basic"], .sign ")", .sign "|",
  .sign "(", .name "SETTINGS", .settings [setting "Date" "YM", setting "Year" "Proleptic"], .sign ")", .sign ")",
  .name "ANY-YEAR-MONTH-SUBSET", .sign "::=", .name "TIME", .sign "(", .sign "(", .name "SETTINGS", .settings [setting "Date" "YM", setting "Year" "Negative"], .sign ")", .sign "|",
  .sign "(", .name "SETTINGS", .settings [setting "Date" "YM", setting "Year" "L5"], .sign ")", .sign ")",
  .name "YEAR-MONTH-DAY-SUBSET", .sign "::=", .name "TIME", .sign "(", .sign "(", .name "SETTINGS", .settings [setting "Date" "YMD", setting "Year" "Basic"], .sign ")", .sign "|",
  .sign "(", .name "SETTINGS", .settings [setting "Date" "YMD", setting "Year" "Proleptic"], .sign ")", .sign ")",
  .name "ANY-YEAR-MONTH-DAY-SUBSET", .sign "::=", .name "TIME", .sign "(", .sign "(", .name "SETTINGS", .settings [setting "Date" "YMD", setting "Year" "Negative"], .sign ")", .sign "|",
  .sign "(", .name "SETTINGS", .settings [setting "Date" "YMD", setting "Year" "L5"], .sign ")", .sign ")",
  .name "YEAR-WEEK-SUBSET", .sign "::=", .name "TIME", .sign "(", .sign "(", .name "SETTINGS", .settings [setting "Date" "YW", setting "Year" "Basic"], .sign ")", .sign "|",
  .sign "(", .name "SETTINGS", .settings [setting "Date" "YW", setting "Year" "Proleptic"], .sign ")", .sign ")",
  .name "ANY-YEAR-WEEK-SUBSET", .sign "::=", .name "TIME", .sign "(", .sign "(", .name "SETTINGS", .settings [setting "Date" "YW", setting "Year" "Negative"], .sign ")", .sign "|",
  .sign "(", .name "SETTINGS", .settings [setting "Date" "YW", setting "Year" "L5"], .sign ")", .sign ")",
  .name "YEAR-WEEK-DAY-SUBSET", .sign "::=", .name "TIME", .sign "(", .sign "(", .name "SETTINGS", .settings [setting "Date" "YWD", setting "Year" "Basic"], .sign ")", .sign "|",
  .sign "(", .name "SETTINGS", .settings [setting "Date" "YWD", setting "Year" "Proleptic"], .sign ")", .sign ")",
  .name "ANY-YEAR-WEEK-DAY-SUBSET", .sign "::=", .name "TIME", .sign "(", .sign "(", .name "SETTINGS", .settings [setting "Date" "YWD", setting "Year" "Negative"], .sign ")", .sign "|",
  .sign "(", .name "SETTINGS", .settings [setting "Date" "YWD", setting "Year" "L5"], .sign ")", .sign ")",
  .name "HOURS-SUBSET", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Time" "H", setting "Local-or-UTC" "L"], .sign ")",
  .name "HOURS-UTC-SUBSET", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Time" "H", setting "Local-or-UTC" "Z"], .sign ")",
  .name "HOURS-AND-DIFF-SUBSET", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Time" "H", setting "Local-or-UTC" "LD"], .sign ")",
  .name "MINUTES-SUBSET", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Time" "HM", setting "Local-or-UTC" "L"], .sign ")",
  .name "MINUTES-UTC-SUBSET", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Time" "HM", setting "Local-or-UTC" "Z"], .sign ")",
  .name "MINUTES-AND-DIFF-SUBSET", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Time" "HM", setting "Local-or-UTC" "LD"], .sign ")",
  .name "SECONDS-SUBSET", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Time" "HMS", setting "Local-or-UTC" "L"], .sign ")",
  .name "SECONDS-UTC-SUBSET", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Time" "HMS", setting "Local-or-UTC" "Z"], .sign ")",
  .name "SECONDS-AND-DIFF-SUBSET", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Time" "HMS", setting "Local-or-UTC" "LD"], .sign ")",
  .name "HOURS-AND-FRACTION-SUBSET", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Time" "HF3", setting "Local-or-UTC" "L"], .sign ")",
  .name "HOURS-UTC-AND-FRACTION-SUBSET", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Time" "HF3", setting "Local-or-UTC" "Z"], .sign ")",
  .name "HOURS-AND-DIFF-AND-FRACTION-SUBSET", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Time" "HF3", setting "Local-or-UTC" "LD"], .sign ")",
  .name "MINUTES-AND-FRACTION-SUBSET", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Time" "HMF3", setting "Local-or-UTC" "L"], .sign ")",
  .name "MINUTES-UTC-AND-FRACTION-SUBSET", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Time" "HMF3", setting "Local-or-UTC" "Z"], .sign ")",
  .name "MINUTES-AND-DIFF-AND-FRACTION-SUBSET", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Time" "HMF3", setting "Local-or-UTC" "LD"], .sign ")",
  .name "SECONDS-AND-FRACTION-SUBSET", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Time" "HMSF3", setting "Local-or-UTC" "L"], .sign ")",
  .name "SECONDS-UTC-AND-FRACTION-SUBSET", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Time" "HMSF3", setting "Local-or-UTC" "Z"], .sign ")",
  .name "SECONDS-AND-DIFF-AND-FRACTION-SUBSET", .sign "::=", .name "TIME", .sign "(", .name "SETTINGS", .settings [setting "Time" "HMSF3", setting "Local-or-UTC" "LD"], .sign ")",
  .name "END"]

/-- The object identifiers and resource identifiers that the text assigns, each by the clause that has it (see X.680, D.1). -/
def assignedValues : List Item := [
  .sign "{", .name "joint-iso-itu-t", .name "asn1", .sign "(", .number "1", .sign ")", .name "specification", .sign "(", .number "0", .sign ")", .name "characterStrings", .sign "(", .number "1", .sign ")", .name "numericString", .sign "(", .number "0", .sign ")", .sign "}",
  .labels [label "Joint-ISO-ITU-T", label "ASN.1", label "Specification", label "Character_Strings", label "Numeric_String"],
  .sign "{", .name "joint-iso-itu-t", .name "asn1", .sign "(", .number "1", .sign ")", .name "specification", .sign "(", .number "0", .sign ")", .name "characterStrings", .sign "(", .number "1", .sign ")", .name "printableString", .sign "(", .number "1", .sign ")", .sign "}",
  .labels [label "Joint-ISO-ITU-T", label "ASN.1", label "Specification", label "Character_Strings", label "Printable_String"],
  .sign "{", .name "joint-iso-itu-t", .name "asn1", .sign "(", .number "1", .sign ")", .name "specification", .sign "(", .number "0", .sign ")", .name "modules", .sign "(", .number "0", .sign ")", .name "iso10646", .sign "(", .number "0", .sign ")", .sign "}",
  .labels [label "Joint-ISO-ITU-T", label "ASN.1", label "Specification", label "Modules", label "ISO_10646"],
  .sign "{", .name "joint-iso-itu-t", .name "asn1", .sign "(", .number "1", .sign ")", .name "specification", .sign "(", .number "0", .sign ")", .name "modules", .sign "(", .number "0", .sign ")", .name "object-identifiers", .sign "(", .number "1", .sign ")", .sign "}",
  .labels [label "Joint-ISO-ITU-T", label "ASN.1", label "Specification", label "Modules", label "Object_Identifiers"]]

/-- The module of the object identifiers that the texts on ASN.1 give (see X.680, D.2). -/
def objectIdentifiers : List Item := [
  .name "ASN1-Object-Identifier-Module", .sign "{", .name "joint-iso-itu-t", .name "asn1", .sign "(", .number "1", .sign ")", .name "specification", .sign "(", .number "0", .sign ")", .name "modules", .sign "(", .number "0", .sign ")", .name "object-identifiers", .sign "(", .number "1", .sign ")", .sign "}",
  .labels [label "Joint-ISO-ITU-T", label "ASN.1", label "Specification", label "Modules", label "Object_Identifiers"],
  .name "DEFINITIONS", .sign "::=", .name "BEGIN",
  .name "numericString", .name "OBJECT", .name "IDENTIFIER", .sign "::=",
  .sign "{", .name "joint-iso-itu-t", .name "asn1", .sign "(", .number "1", .sign ")", .name "specification", .sign "(", .number "0", .sign ")", .name "characterStrings", .sign "(", .number "1", .sign ")", .name "numericString", .sign "(", .number "0", .sign ")", .sign "}",
  .name "printableString", .name "OBJECT", .name "IDENTIFIER", .sign "::=",
  .sign "{", .name "joint-iso-itu-t", .name "asn1", .sign "(", .number "1", .sign ")", .name "specification", .sign "(", .number "0", .sign ")", .name "characterStrings", .sign "(", .number "1", .sign ")", .name "printableString", .sign "(", .number "1", .sign ")", .sign "}",
  .name "asn1CharacterModule", .name "OBJECT", .name "IDENTIFIER", .sign "::=",
  .sign "{", .name "joint-iso-itu-t", .name "asn1", .sign "(", .number "1", .sign ")", .name "specification", .sign "(", .number "0", .sign ")", .name "modules", .sign "(", .number "0", .sign ")", .name "iso10646", .sign "(", .number "0", .sign ")", .sign "}",
  .name "asn1ObjectIdentifierModule", .name "OBJECT", .name "IDENTIFIER", .sign "::=",
  .sign "{", .name "joint-iso-itu-t", .name "asn1", .sign "(", .number "1", .sign ")", .name "specification", .sign "(", .number "0", .sign ")", .name "modules", .sign "(", .number "0", .sign ")", .name "object-identifiers", .sign "(", .number "1", .sign ")", .sign "}",
  .name "ber", .name "OBJECT", .name "IDENTIFIER", .sign "::=",
  .sign "{", .name "joint-iso-itu-t", .name "asn1", .sign "(", .number "1", .sign ")", .name "basic-encoding", .sign "(", .number "1", .sign ")", .sign "}",
  .name "cer", .name "OBJECT", .name "IDENTIFIER", .sign "::=",
  .sign "{", .name "joint-iso-itu-t", .name "asn1", .sign "(", .number "1", .sign ")", .name "ber-derived", .sign "(", .number "2", .sign ")", .name "canonical-encoding", .sign "(", .number "0", .sign ")", .sign "}",
  .name "der", .name "OBJECT", .name "IDENTIFIER", .sign "::=",
  .sign "{", .name "joint-iso-itu-t", .name "asn1", .sign "(", .number "1", .sign ")", .name "ber-derived", .sign "(", .number "2", .sign ")", .name "distinguished-encoding", .sign "(", .number "1", .sign ")", .sign "}",
  .name "perBasicAligned", .name "OBJECT", .name "IDENTIFIER", .sign "::=",
  .sign "{", .name "joint-iso-itu-t", .name "asn1", .sign "(", .number "1", .sign ")", .name "packed-encoding", .sign "(", .number "3", .sign ")", .name "basic", .sign "(", .number "0", .sign ")", .name "aligned", .sign "(", .number "0", .sign ")", .sign "}",
  .name "perBasicUnaligned", .name "OBJECT", .name "IDENTIFIER", .sign "::=",
  .sign "{", .name "joint-iso-itu-t", .name "asn1", .sign "(", .number "1", .sign ")", .name "packed-encoding", .sign "(", .number "3", .sign ")", .name "basic", .sign "(", .number "0", .sign ")", .name "unaligned", .sign "(", .number "1", .sign ")", .sign "}",
  .name "perCanonicalAligned", .name "OBJECT", .name "IDENTIFIER", .sign "::=",
  .sign "{", .name "joint-iso-itu-t", .name "asn1", .sign "(", .number "1", .sign ")", .name "packed-encoding", .sign "(", .number "3", .sign ")", .name "canonical", .sign "(", .number "1", .sign ")", .name "aligned", .sign "(", .number "0", .sign ")", .sign "}",
  .name "perCanonicalUnaligned", .name "OBJECT", .name "IDENTIFIER", .sign "::=",
  .sign "{", .name "joint-iso-itu-t", .name "asn1", .sign "(", .number "1", .sign ")", .name "packed-encoding", .sign "(", .number "3", .sign ")", .name "canonical", .sign "(", .number "1", .sign ")", .name "unaligned", .sign "(", .number "1", .sign ")", .sign "}",
  .name "xerBasic", .name "OBJECT", .name "IDENTIFIER", .sign "::=",
  .sign "{", .name "joint-iso-itu-t", .name "asn1", .sign "(", .number "1", .sign ")", .name "xml-encoding", .sign "(", .number "5", .sign ")", .name "basic", .sign "(", .number "0", .sign ")", .sign "}",
  .name "xerCanonical", .name "OBJECT", .name "IDENTIFIER", .sign "::=",
  .sign "{", .name "joint-iso-itu-t", .name "asn1", .sign "(", .number "1", .sign ")", .name "xml-encoding", .sign "(", .number "5", .sign ")", .name "canonical", .sign "(", .number "1", .sign ")", .sign "}",
  .name "xerExtended", .name "OBJECT", .name "IDENTIFIER", .sign "::=",
  .sign "{", .name "joint-iso-itu-t", .name "asn1", .sign "(", .number "1", .sign ")", .name "xml-encoding", .sign "(", .number "5", .sign ")", .name "extended", .sign "(", .number "2", .sign ")", .sign "}",
  .name "END"]

/-- The class TYPE-IDENTIFIER (see X.681, A.2). -/
def typeIdentifier : List Item := [
  .name "TYPE-IDENTIFIER", .sign "::=", .name "CLASS",
  .sign "{",
  .field "id", .name "OBJECT", .name "IDENTIFIER", .name "UNIQUE", .sign ",",
  .field "Type",
  .sign "}",
  .name "WITH", .name "SYNTAX", .sign "{", .field "Type", .name "IDENTIFIED", .name "BY", .field "id", .sign "}"]

/-- The class ABSTRACT-SYNTAX (see X.681, B.2). -/
def abstractSyntax : List Item := [
  .name "ABSTRACT-SYNTAX", .sign "::=", .name "CLASS",
  .sign "{",
  .field "id", .name "OBJECT", .name "IDENTIFIER", .name "UNIQUE", .sign ",",
  .field "Type", .sign ",",
  .field "property", .name "BIT", .name "STRING", .sign "{", .name "handles-invalid-encodings", .sign "(", .number "0", .sign ")", .sign "}", .name "DEFAULT", .sign "{", .sign "}",
  .sign "}",
  .name "WITH", .name "SYNTAX", .sign "{",
  .field "Type", .name "IDENTIFIED", .name "BY", .field "id", .sign "[", .name "HAS", .name "PROPERTY", .field "property", .sign "]",
  .sign "}"]

/-- The type whose values are the notation for INSTANCE OF (see X.681, C.7). -/
def associatedInstanceOf : List Item := [
  .name "SEQUENCE", .sign "{",
  .name "type-id", .sign "<", .name "DefinedObjectClass", .sign ">", .sign ".", .field "id", .sign ",",
  .name "value", .sign "[", .number "0", .sign "]", .sign "<", .name "DefinedObjectClass", .sign ">", .sign ".", .field "Type",
  .sign "}"]

/-- The same, when a table constrains it (see X.682, A.2). -/
def constrainedInstanceOf : List Item := [
  .name "SEQUENCE", .sign "{",
  .name "type-id", .sign "<", .name "DefinedObjectClass", .sign ">", .sign ".", .field "id", .sign "(", .sign "{", .sign "<", .name "DefinedObjectSet", .sign ">", .sign "}", .sign ")", .sign ",",
  .name "value", .sign "[", .number "0", .sign "]", .sign "<", .name "DefinedObjectClass", .sign ">", .sign ".", .field "Type", .sign "(", .sign "{", .sign "<", .name "DefinedObjectSet", .sign ">", .sign "}", .sign "{", .sign "@", .sign ".", .name "type-id", .sign "}", .sign ")",
  .sign "}"]

/-- The type by which values of INSTANCE OF are encoded (see X.690, 8.16.1). -/
def encodedInstanceOf : List Item := [
  .sign "[", .name "UNIVERSAL", .number "8", .sign "]", .name "IMPLICIT", .name "SEQUENCE", .sign "{",
  .name "type-id", .sign "<", .name "DefinedObjectClass", .sign ">", .sign ".", .field "id", .sign ",",
  .name "value", .sign "[", .number "0", .sign "]", .name "EXPLICIT", .sign "<", .name "DefinedObjectClass", .sign ">", .sign ".", .field "Type",
  .sign "}"]

/-- The type by which values of EXTERNAL are encoded (see X.690, 8.18.1). -/
def encodedExternal : List Item := [
  .sign "[", .name "UNIVERSAL", .number "8", .sign "]", .name "IMPLICIT", .name "SEQUENCE", .sign "{",
  .name "direct-reference", .name "OBJECT", .name "IDENTIFIER", .name "OPTIONAL", .sign ",",
  .name "indirect-reference", .name "INTEGER", .name "OPTIONAL", .sign ",",
  .name "data-value-descriptor", .name "ObjectDescriptor", .name "OPTIONAL", .sign ",",
  .name "encoding", .name "CHOICE", .sign "{",
  .name "single-ASN1-type", .sign "[", .number "0", .sign "]", .name "ABSTRACT-SYNTAX", .sign ".", .field "Type", .sign ",",
  .name "octet-aligned", .sign "[", .number "1", .sign "]", .name "IMPLICIT", .name "OCTET", .name "STRING", .sign ",",
  .name "arbitrary", .sign "[", .number "2", .sign "]", .name "IMPLICIT", .name "BIT", .name "STRING", .sign "}", .sign "}"]

/-- The words that cannot be literals, since something else begins with them (see X.681, 10.6). -/
def wordsThatBegin : List Item := [
  .name "ABSTRACT-SYNTAX",
  .name "BIT",
  .name "BOOLEAN",
  .name "CHARACTER",
  .name "CHOICE",
  .name "CONTAINING",
  .name "DATE",
  .name "DATE-TIME",
  .name "DURATION",
  .name "EMBEDDED",
  .name "END",
  .name "ENUMERATED",
  .name "EXTERNAL",
  .name "FALSE",
  .name "INSTANCE",
  .name "INTEGER",
  .name "MINUS-INFINITY",
  .name "NOT-A-NUMBER",
  .name "NULL",
  .name "OBJECT",
  .name "OCTET",
  .name "OID-IRI",
  .name "PLUS-INFINITY",
  .name "REAL",
  .name "RELATIVE-OID",
  .name "RELATIVE-OID-IRI",
  .name "SEQUENCE",
  .name "SET",
  .name "TIME",
  .name "TIME-OF-DAY",
  .name "TRUE",
  .name "TYPE-IDENTIFIER"]

/-- The names of BER, CER and DER: object identifier, resource identifier, description (see X.690, 12.2 to 12.4). -/
def encodingRules : List (List Item) := [
  [.sign "{", .name "joint-iso-itu-t", .name "asn1", .sign "(", .number "1", .sign ")", .name "basic-encoding", .sign "(", .number "1", .sign ")", .sign "}", .labels [label "ASN.1", label "Basic-Encoding"], .quoted "Basic Encoding of a single ASN.1 type"],
  [.sign "{", .name "joint-iso-itu-t", .name "asn1", .sign "(", .number "1", .sign ")", .name "ber-derived", .sign "(", .number "2", .sign ")", .name "canonical-encoding", .sign "(", .number "0", .sign ")", .sign "}", .labels [label "ASN.1", label "BER-Derived", label "Canonical-Encoding"], .quoted "Canonical encoding of a single ASN.1 type"],
  [.sign "{", .name "joint-iso-itu-t", .name "asn1", .sign "(", .number "1", .sign ")", .name "ber-derived", .sign "(", .number "2", .sign ")", .name "distinguished-encoding", .sign "(", .number "1", .sign ")", .sign "}", .labels [label "ASN.1", label "BER-Derived", label "Distinguished-Encoding"], .quoted "Distinguished encoding of a single ASN.1 type"]]

end Crypto.Asn1.Gen
