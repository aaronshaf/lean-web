// mode: strict
// differs: V8
// V8 does not have Math.sumPrecise yet. ES2026 does (§21.3.2.34).
log(Math.sumPrecise([1, 2]));
