import ImportedProofs.Secp256k1Sign.WhoSendPublic

namespace Discv5.OnWhoareyou

open SendMessage.Layout (child_nat adjustment stack_start)
open Crypto.Baseline (Region)
variable {i : Input}

theorem child_stack (v : i.layout.Valid i.send) (b : Nat)
    (lo : i.layout.linkBytes ≤ b) (hi : b < i.layout.own + i.layout.linkBytes) :
    i.layout.stack.Contains (i.layout.childSP + BitVec.ofNat 64 b) := by
  have top := child_nat v
  have low : i.layout.stack.base.toNat = i.layout.sp.toNat - i.layout.depth :=
    stack_start v (Nat.le_refl _)
  have width : i.layout.stack.bytes = i.layout.depth + i.layout.linkBytes := rfl
  have room := v.stackRoom
  have adj := (adjustment i.layout).1
  have fits := i.layout.sp.isLt
  have off : (i.layout.childSP + BitVec.ofNat 64 b).toNat = i.layout.childSP.toNat + b := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  unfold Region.Contains
  omega

end Discv5.OnWhoareyou
