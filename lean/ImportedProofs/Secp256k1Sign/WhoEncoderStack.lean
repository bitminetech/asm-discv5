import ImportedProofs.Secp256k1Sign.WhoEncoderPublic
import ImportedProofs.Secp256k1Sign.WhoSealed
import ImportedProofs.Discv5SendMessage.Vault

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open Crypto.Baseline (Region Address)
open SendMessage.Layout (child_nat adjustment frame_valid stack_start header_region output_region)

set_option maxHeartbeats 1900000

variable {i : Input} {q : Address} {j : Nat} {code : Address → Prop}

theorem child_saved (v : i.layout.Valid i.send) (b : Nat)
    (lo : i.layout.linkBytes ≤ b) (hi : b < i.layout.own + i.layout.linkBytes) :
    SendMessage.encoderLoan i.layout code (i.layout.childSP + BitVec.ofNat 64 b) := by
  have top := child_nat v
  have low : i.layout.stack.base.toNat = i.layout.sp.toNat - i.layout.depth :=
    stack_start v (Nat.le_refl _)
  have width : i.layout.stack.bytes = i.layout.depth + i.layout.linkBytes := rfl
  have addr : i.layout.frame.stack.base.toNat + i.layout.frame.depth = i.layout.childSP.toNat :=
    (frame_valid v).low_address
  have len : i.layout.frame.stack.bytes = i.layout.frame.depth + i.layout.linkBytes := rfl
  have room := v.stackRoom
  have adj := (adjustment i.layout).1
  have fits := i.layout.sp.isLt
  have off : (i.layout.childSP + BitVec.ofNat 64 b).toNat = i.layout.childSP.toNat + b := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  have saved : i.layout.stack.Contains (i.layout.childSP + BitVec.ofNat 64 b) := by
    unfold Region.Contains
    omega
  refine .inr ⟨.inl saved,?_⟩
  rintro (st|head|out)
  · unfold Region.Contains at st
    omega
  · exact v.stackScratch _ ⟨saved,(header_region v).2.2 _ head⟩
  · exact v.stackScratch _ ⟨saved,(output_region v).2.1.2 _ out⟩

theorem encoder_saved {m n : Memory} {status : Address} {packet : PacketEncode.Input}
    (v : i.layout.Valid i.send)
    (result : PacketEncode.Result (encoder i j) i.layout.frame packet
      (SendMessage.encoderLoan i.layout code) m n status) (b : Nat)
    (lo : i.layout.linkBytes ≤ b) (hi : b < i.layout.own + i.layout.linkBytes) :
    n.read8 (i.layout.childSP + BitVec.ofNat 64 b) =
      m.read8 (i.layout.childSP + BitVec.ofNat 64 b) :=
  result.shared _ (.inl (child_saved v b lo hi))

end Discv5.OnWhoareyou
