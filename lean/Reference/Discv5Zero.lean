import Init

namespace Discv5.Zero

abbrev Address := BitVec 64
abbrev Memory := Address → BitVec 8

/-- Zero the requested byte extent, preserving the prior bytes elsewhere. -/
def reference (before : Memory) (dst : Address) (n : Nat) (addr : Address) : BitVec 8 :=
  if dst.toNat ≤ addr.toNat ∧ addr.toNat < dst.toNat + n then 0 else before addr

def returnPointer (dst : Address) (n : Nat) : Address :=
  dst + BitVec.ofNat 64 n

end Discv5.Zero
