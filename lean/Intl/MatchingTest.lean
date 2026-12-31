import Intl.Matching

/-!
# Tests of the matching of language tags

The examples of RFC 4647, by their sections.
-/

namespace Intl.Matching

/-- The tags of a list that a range matches. -/
def found (matches_ : (range tag : Subtags) → Bool) (range : String) (tags : List String) : List String := tags.filter fun tag => matches_ (subtags range) (subtags tag)

/-- The tag that is found for a list of ranges, or `default`. -/
def best (tags ranges : List String) : String := ((lookup (tags.map subtags) (ranges.map subtags)).map ("-".intercalate ·)).getD "default"

/-- spec 017 FR10 (RFC 4647 §2.1, §2.2): which ranges there are. -/
def ranges : Bool :=
  ["*", "de", "de-DE", "de-1996", "abcdefgh-12345678"].all (fun r => isBasicRange (subtags r)) && ["", "*-DE", "de-*", "d1", "de--DE", "abcdefghi", "de_DE"].all (fun r => !isBasicRange (subtags r)) &&
  ["*", "*-DE", "de-*-DE", "de-DE"].all (fun r => isExtendedRange (subtags r)) && ["", "-DE", "de-**", "d1-*"].all fun r => !isExtendedRange (subtags r)

/-- spec 017 FR10 (RFC 4647 §3.3.1): a basic range is the beginning of a tag, and ends where a subtag ends. -/
def basicFiltering : Bool :=
  found matchesBasic "de-de" ["de-DE-1996", "de-DE", "de-Deva", "de-Latn-DE", "de"] == ["de-DE-1996", "de-DE"] && found matchesBasic "*" ["de", "i-default"] == ["de", "i-default"] &&
  found matchesBasic "de-CH" ["de", "de-CH-1996"] == ["de-CH-1996"]

/-- spec 017 FR10 (RFC 4647 §3.3.2): the tags that `de-*-DE` matches and those that it does not, and the same for `de-DE`. -/
def extendedFiltering : Bool :=
  let yes := ["de-DE", "de-de", "de-Latn-DE", "de-Latf-DE", "de-DE-x-goethe", "de-Latn-DE-1996", "de-Deva-DE"]
  ["de-*-DE", "de-DE"].all (fun range => found matchesExtended range (yes ++ ["de", "de-x-DE", "de-Deva"]) == yes) &&
  found matchesExtended "*-CH" ["de-CH", "fr-Latn-CH", "ch", "it"] == ["de-CH", "fr-Latn-CH"]

/-- spec 017 FR10 (RFC 4647 §3.2): an extended range as a basic one. -/
def basicRanges : Bool := toBasic (subtags "en-*-US") == subtags "en-US" && toBasic (subtags "*-US") == ["*"] && toBasic (subtags "fr") == ["fr"]

/-- spec 017 FR10 (RFC 4647 §3.4, §3.4.1): how a range gets shorter, and in which order several are looked for. -/
def lookups : Bool :=
  let steps (range : String) : List String := ((List.range 5).foldl (fun (all, r) _ => if r.isEmpty then (all, r) else (all ++ ["-".intercalate r], truncated r)) ([], subtags range)).1
  steps "zh-Hant-CN-x-private1-private2" == ["zh-Hant-CN-x-private1-private2", "zh-Hant-CN-x-private1", "zh-Hant-CN", "zh-Hant", "zh"] &&
  best ["de", "de-CH-1996"] ["de-ch"] == "de" && best ["de-CH", "de"] ["de-ch"] == "de-CH" && best ["en"] ["de"] == "default" &&
  best ["zh", "fr"] ["fr-FR", "zh-Hant"] == "fr" && best ["zh", "ja"] ["fr-FR", "zh-Hant", "ja-JP"] == "zh" && best ["ja"] ["fr-FR", "zh-Hant", "ja-JP"] == "ja" &&
  best ["en", "de"] ["*", "de"] == "de" && best ["en"] ["*"] == "default" && best ["de"] ["de-*-CH"] == "de"

#guard ranges
#guard basicFiltering
#guard extendedFiltering
#guard basicRanges
#guard lookups

end Intl.Matching
