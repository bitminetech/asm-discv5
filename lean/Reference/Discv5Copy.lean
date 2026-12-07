import Init.Data.BitVec

namespace Discv5.Copy

/-- The reference copies the source byte sequence in address order. -/
def reference (source : List (BitVec 8)) : List (BitVec 8) := source

end Discv5.Copy
