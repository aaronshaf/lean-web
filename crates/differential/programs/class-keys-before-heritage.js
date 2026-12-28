// mode: strict
// differs: V8
// V8 computes the names of a class's elements before it says that the class extends something that is no
// constructor. The standard looks at that first (§15.7.14).
class A extends 0 { [prim('key', 'a')] = 1; }
