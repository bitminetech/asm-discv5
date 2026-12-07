import Std

namespace Discv5.LoadBE

/-- Positional value of bytes in network order. The first byte has the highest weight. -/
def reference : List UInt8 → Nat
  | [] => 0
  | byte :: tail => byte.toNat * 256 ^ tail.length + reference tail

end Discv5.LoadBE
