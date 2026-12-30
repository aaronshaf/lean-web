import Web.InfraRun

/-!
# The algorithms of the Infra Standard, run: lists, sets, maps

`InfraRun.lean` says how a case runs, and `InfraTest.lean` has the others.
-/

namespace Web.InfraTest

open Ecma Machine Notation

/-! ## Lists (§5.1), sets, maps -/

def ex : V := .xs [1, 2, 3, 4]
def abc : V := .xs [.s u%"a", .s u%"b", .s u%"c"]
/-- Two tuples with the same items, as two lists in the store, are one tuple to a set or a map. -/
def pair (a b : Int) : V := .xs [.n a, .n b]
def point (a b : Int) : V := .r n%"boundary point" [(n%"node", .n a), (n%"offset", .n b)]

def lists : List (Name × List V × V) := [
  (n%"ItemAt", [ex, 2], 3), (n%"SizeOf", [ex], 4), (n%"HasNoItems", [.xs []], T), (n%"HasNoItems", [ex], F), (n%"IsAnItemOf", [3, ex], T), (n%"IsAnItemOf", [5, ex], F),
  (n%"IsAnItemOf", [pair 1 2, .xs [pair 2 1, pair 1 2]], T), (n%"IsAnItemOf", [point 1 2, .xs [point 1 2]], T), (n%"IsAnItemOf", [point 1 2, .xs [point 1 3]], F),
  (n%"HasTheIndex", [ex, 3], T), (n%"HasTheIndex", [ex, 4], F), (n%"HasTheIndex", [ex, .n (-1)], F), (n%"Exists", [ex, 0], T), (n%"Exists", [.xs [], 0], F),
  (n%"Exists", [abc, .s u%"b"], T), (n%"Exists", [abc, .s u%"d"], F),
  (n%"ItemsOf", [point 1 2], .xs [1, 2]), (n%"ItemsOf", [ex], ex), (n%"ItemAt", [point 1 2, 1], 2), (n%"AreTheSame", [point 1 2, pair 1 2], T),
  (n%"AreTheSame", [pair 1 2, pair 1 2], T), (n%"AreTheSame", [pair 1 2, .xs [1]], F), (n%"AreTheSame", [.r n%"request" [], .r n%"request" []], F),
  (n%"SliceAList", [ex, 1, 3], .xs [2, 3]), (n%"SliceAList", [ex, 1], .xs [2, 3, 4]), (n%"SliceAList", [ex], ex), (n%"CloneOf", [ex], ex),
  (n%"IndicesOf", [abc], .xs [0, 1, 2]), (n%"IndicesOf", [.xs []], .xs []), (n%"ReverseAList", [ex], .xs [4, 3, 2, 1]),
  (n%"HasDuplicates", [.xs [1, 2, 1]], T), (n%"HasDuplicates", [ex], F), (n%"RemoveItemsThat", [.f n%"IsAnASCIIDigit", .xs [0x30, 0x41]], T), (n%"RemoveItemsThat", [.f n%"IsAnASCIIDigit", .xs [0x41]], F),
  (n%"SortInAscendingOrder", [.xs [.s u%"b", .s u%"a", .s u%"", .s u%"ab"], .f n%"IsCodeUnitLessThan"], .xs [.s u%"", .s u%"a", .s u%"ab", .s u%"b"]),
  (n%"SortInDescendingOrder", [.xs [.s u%"b", .s u%"a", .s u%"", .s u%"ab"], .f n%"IsCodeUnitLessThan"], .xs [.s u%"b", .s u%"ab", .s u%"a", .s u%""]),
  -- sets
  (n%"CreateASet", [.xs [1, 2, 1, 3, 2]], .xs [1, 2, 3]), (n%"IsASubset", [.xs [2, 1], ex], T), (n%"IsASubset", [.xs [5], ex], F), (n%"IsASuperset", [ex, .xs [4]], T),
  (n%"IsAnEqualSet", [.xs [1, 2], .xs [2, 1]], T), (n%"IsAnEqualSet", [.xs [1, 2], .xs [1]], F), (n%"IsAnEqualSet", [.xs [1], .xs [1, 2]], F),
  (n%"Intersection", [.xs [1, 2, 3], .xs [3, 2, 5]], .xs [2, 3]), (n%"Union", [.xs [1, 2], .xs [3, 2]], .xs [1, 2, 3]), (n%"Difference", [.xs [1, 2, 3], .xs [2]], .xs [1, 3]),
  -- a set of tuples: each operation finds one by its items
  (n%"HasDuplicates", [.xs [pair 1 2, pair 2 1, pair 1 2]], T), (n%"CreateASet", [.xs [pair 1 2, pair 1 2]], .xs [pair 1 2]), (n%"IsASubset", [.xs [point 1 2], .xs [point 2 1, point 1 2]], T),
  (n%"IsAnEqualSet", [.xs [pair 1 2, pair 2 1], .xs [pair 2 1, pair 1 2]], T), (n%"Intersection", [.xs [pair 1 2, pair 3 4], .xs [pair 3 4]], .xs [pair 3 4]),
  (n%"Union", [.xs [pair 1 2], .xs [pair 1 2, pair 3 4]], .xs [pair 1 2, pair 3 4]), (n%"Difference", [.xs [pair 1 2, pair 3 4], .xs [pair 3 4]], .xs [pair 1 2]),
  -- §5.1.3 in docs/open-points.md: a range that ends before it starts
  (n%"TheRange", [0, .n (-1)], .xs []),
  (n%"TheRange", [1, 4], ex), (n%"TheRange", [1, 1], .xs [1]), (n%"TheExclusiveRange", [1, 4], .xs [1, 2, 3]), (n%"TheExclusiveRange", [2, 2], .xs []),
  -- stacks and queues
  (n%"PopFrom", [ex], 4), (n%"PopFrom", [.xs []], .e n%"nothing"), (n%"PeekInto", [ex], 4), (n%"PeekInto", [.xs []], .e n%"nothing"),
  (n%"DequeueFrom", [ex], 1), (n%"DequeueFrom", [.xs []], .e n%"nothing")]

/-- spec 020 FR1 (Infra §5.1): what is asked of lists, stacks, queues and sets, and what is made of them. -/
theorem lists_agree : agree lists = true := by decide +kernel

def changes : List (Name × List V × List V) := [
  (n%"SetItemAt", [ex, 0, 9], [.xs [9, 2, 3, 4], 0, 9]),
  -- "Removing x from the list « x, y, z, x » is to remove all items from the list that are equal to x. The list now is equivalent to « y, z »"
  (n%"RemoveItem", [7, .xs [7, 8, 9, 7]], [7, .xs [8, 9]]), (n%"RemoveItem", [pair 1 2, .xs [pair 1 2, pair 2 1]], [pair 1 2, .xs [pair 2 1]]),
  -- "Removing all items that start with the string "a" from the list « "a", "b", "ab", "ba" » … equivalent to « "b", "ba" »"
  (n%"RemoveAllThatMatch", [.f n%"IsAnASCIIDigit", .xs [0x30, 0x61, 0x39, 0x62]], [.other, .xs [0x61, 0x62]]),
  (n%"ReplaceAllThatMatch", [.f n%"IsTwo", 9, .xs [2, 1, 2]], [.other, 9, .xs [9, 1, 9]]), (n%"ReplaceAllThatMatch", [.f n%"IsTwo", 9, .xs [1, 3]], [.other, 9, .xs [1, 3]]),
  (n%"ReplaceItem", [2, 9, .xs [2, 1, 2]], [2, 9, .xs [9, 1, 9]]), (n%"ReplaceItem", [pair 1 2, 9, .xs [pair 1 2, pair 2 1]], [pair 1 2, 9, .xs [9, pair 2 1]]),
  (n%"AddToSet", [pair 1 2, .xs [pair 1 2]], [pair 1 2, .xs [pair 1 2]]), (n%"PrependToSet", [point 1 2, .xs [point 1 2]], [point 1 2, .xs [point 1 2]]),
  (n%"ExtendASet", [.xs [pair 1 2], .xs [pair 3 4, pair 1 2]], [.xs [pair 1 2, pair 3 4], .xs [pair 3 4, pair 1 2]]),
  (n%"ReplaceInSet", [.xs [pair 1 2, 7, pair 3 4], pair 3 4, pair 1 2], [.xs [pair 1 2, 7], pair 3 4, pair 1 2]),
  (n%"PushOnto", [5, .xs [1]], [5, .xs [1, 5]]), (n%"PopFrom", [ex], [.xs [1, 2, 3]]), (n%"PeekInto", [ex], [ex]), (n%"EnqueueIn", [5, .xs [1]], [5, .xs [1, 5]]), (n%"DequeueFrom", [ex], [.xs [2, 3, 4]]),
  (n%"AddToSet", [2, .xs [1, 2]], [2, .xs [1, 2]]), (n%"AddToSet", [3, .xs [1, 2]], [3, .xs [1, 2, 3]]), (n%"PrependToSet", [3, .xs [1, 2]], [3, .xs [3, 1, 2]]), (n%"PrependToSet", [2, .xs [1, 2]], [2, .xs [1, 2]]),
  (n%"ExtendASet", [.xs [1, 2], .xs [2, 3]], [.xs [1, 2, 3], .xs [2, 3]]),
  -- "Replacing "a" with "c" within the ordered set « "a", "b", "c" » gives « "c", "b" ». Within « "c", "b", "a" » it gives « "c", "b" » as well."
  (n%"ReplaceInSet", [abc, .s u%"a", .s u%"c"], [.xs [.s u%"c", .s u%"b"], .s u%"a", .s u%"c"]),
  (n%"ReplaceInSet", [.xs [.s u%"c", .s u%"b", .s u%"a"], .s u%"a", .s u%"c"], [.xs [.s u%"c", .s u%"b"], .s u%"a", .s u%"c"]),
  (n%"ReplaceInSet", [.xs [1, 2], 5, 6], [.xs [1, 2], 5, 6]),
  (n%"Emptied", [.xs [1, 2]], [.xs []]), (n%"Emptied", [.m [(1, 2)]], [.m []])]

/-- spec 020 FR1 (Infra §5.1): what a list, a stack, a queue or a set has after it is changed. -/
theorem changes_agree : leaves changes = true := by decide +kernel

def ab : V := .m [(.s u%"a", .s u%"x"), (.s u%"b", .s u%"y")]

def maps : List (Name × List V × V) := [
  (n%"MapOf", [.xs [.s u%"a", .s u%"x"], .xs [.s u%"b", .s u%"y"]], ab), (n%"MapOf", [], .m []), (n%"MapOf", [.xs [1, 2], .xs [1, 3]], .m [(1, 3)]),
  (n%"MapHas", [ab, .s u%"a"], T), (n%"MapHas", [ab, .s u%"c"], F), (n%"MapHas", [.m [(pair 1 2, 1)], pair 1 2], T), (n%"MapGet", [.m [(point 1 2, 7)], point 1 2], 7),
  (n%"MapGet", [ab, .s u%"b"], .s u%"y"), (n%"MapGet", [ab, .s u%"c", .null], .null), (n%"MapGet", [ab, .s u%"a", .null], .s u%"x"),
  (n%"ItemAt", [ab, .s u%"a"], .s u%"x"), (n%"SizeOf", [ab], 2), (n%"HasNoItems", [.m []], T), (n%"HasNoItems", [ab], F), (n%"IsAnItemOf", [.s u%"b", ab], T),
  (n%"MapKeys", [ab], .xs [.s u%"a", .s u%"b"]), (n%"MapValues", [ab], .xs [.s u%"x", .s u%"y"]), (n%"PairsOf", [ab], .xs [.xs [.s u%"a", .s u%"x"], .xs [.s u%"b", .s u%"y"]]),
  (n%"CloneOf", [ab], ab),
  (n%"Exists", [ab, .s u%"a"], T), (n%"Exists", [ab, .s u%"c"], F), (n%"Exists", [.m [(1, 2)], 0], F),
  (n%"SortAMapInAscendingOrder", [.m [(2, 5), (3, 6), (1, 7)], .f n%"HasALowerKey"], .m [(1, 7), (2, 5), (3, 6)]),
  (n%"SortAMapInDescendingOrder", [.m [(2, 5), (3, 6), (1, 7)], .f n%"HasALowerKey"], .m [(3, 6), (2, 5), (1, 7)])]

/-- spec 020 FR1 (Infra §5.2): what is asked of maps, and what is made of them. A tuple is a key by its items. -/
theorem maps_agree : agree maps = true := by decide +kernel

def mapChanges : List (Name × List V × List V) := [
  (n%"MapSet", [ab, .s u%"a", 1], [.m [(.s u%"a", 1), (.s u%"b", .s u%"y")], .s u%"a", 1]), (n%"MapSet", [.m [(1, 2)], 3, 4], [.m [(1, 2), (3, 4)], 3, 4]),
  (n%"SetItemAt", [.m [(pair 1 2, 2)], pair 1 2, 4], [.m [(pair 1 2, 4)], pair 1 2, 4]),
  (n%"MapRemove", [ab, .s u%"a"], [.m [(.s u%"b", .s u%"y")], .s u%"a"]), (n%"MapRemove", [ab, .s u%"c"], [ab, .s u%"c"]), (n%"RemoveItem", [.s u%"b", ab], [.s u%"b", .m [(.s u%"a", .s u%"x")]]),
  (n%"ClearAMap", [ab], [.m []]),
  (n%"MapRemove", [.m [(pair 1 2, 3), (pair 2 1, 4)], pair 1 2], [.m [(pair 2 1, 4)], pair 1 2]),
  (n%"RemoveEntriesThat", [.f n%"HasTheKeyA", ab], [.other, .m [(.s u%"b", .s u%"y")]]), (n%"RemoveEntriesThat", [.f n%"HasTheKeyA", .m [(.s u%"b", 1)]], [.other, .m [(.s u%"b", 1)]])]

/-- spec 020 FR1 (Infra §5.2): what a map has after it is changed: a key that is there keeps its place. -/
theorem map_changes_agree : leaves mapChanges = true := by decide +kernel

end Web.InfraTest
