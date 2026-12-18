import ImportedProofs.Discv5OnMessagePacket.Buffers

namespace Discv5.OnMessagePacket
open Crypto.Baseline (Address Region)
open SendMessage (Layout Within)

def childArea (sp : Address) (depth : Nat) : Region := ⟨sp - BitVec.ofNat 64 depth,depth⟩

variable {l : Layout} {d : SendMessage.Input}

/-- The caller frame and any pushed return address precede the child frame.
    All sizes are independent of the encrypted data. -/
theorem stack_slice (v : l.Valid d) (sp : Address) (prefixSize depth : Nat)
    (fit : prefixSize + depth ≤ l.depth)
    (ptr : sp = l.sp - BitVec.ofNat 64 prefixSize) :
    depth ≤ sp.toNat ∧ Within (childArea sp depth) l.stack := by
  have lower := v.stackRoom
  have top := l.sp.isLt
  have sub {a : Address} {n : Nat} (ok : n ≤ a.toNat) :
      (a - BitVec.ofNat 64 n).toNat = a.toNat - n := by
    have := a.isLt
    rw [BitVec.toNat_sub_of_le]
    · rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    · rw [BitVec.le_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      exact ok
  have here : sp.toNat = l.sp.toNat - prefixSize := by
    rw [ptr,sub (by omega)]
  have base : (childArea sp depth).base.toNat = sp.toNat - depth := sub (by omega)
  have low : l.stack.base.toNat = l.sp.toNat - l.depth := sub lower
  have length : (childArea sp depth).bytes = depth := rfl
  have extent : l.stack.bytes = l.depth + l.linkBytes := rfl
  refine ⟨by omega,?_,?_⟩
  · unfold Region.Valid
    omega
  · intro q h
    unfold Region.Contains at h ⊢
    omega

theorem stack_output (v : l.Valid d) {k : Nat} (buf : DecryptRegions l k)
    {stack : Region} (reserved : Within stack l.stack) :
    stack.Disjoint l.plaintext :=
  reserved.left (buf.destination.right v.stackScratch)

end Discv5.OnMessagePacket
