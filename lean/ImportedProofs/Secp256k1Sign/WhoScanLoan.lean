import ImportedProofs.Secp256k1Sign.WhoSendStack
import ImportedProofs.Secp256k1Sign.WhoRebase

namespace Discv5.OnWhoareyou

open Crypto.Baseline (Address Region)
open SendMessage.Layout (child_nat adjustment stack_start depth_exact)
open RequestDispatch (Space)
open Reply (upper)

set_option maxHeartbeats 1600000
variable {i : Input} {code : Address → Prop}

/-- The scan borrows the saved caller bytes as read-only shared memory.
The x86 return address pushed by the call itself is outside this interval. -/
def scanLoan (l : SendMessage.Layout) (code : Address → Prop) (q : Address) :=
  code q ∨ ∃ b, l.linkBytes ≤ b ∧ b < l.own + l.linkBytes ∧ q = l.childSP + BitVec.ofNat 64 b

theorem resend_depth (l : SendMessage.Layout) :
    l.own + l.linkBytes + (upper l).bytes ≤ l.depth := by
  rw [depth_exact]
  unfold upper SendMessage.Layout.own SendMessage.Layout.linkBytes PacketEncode.Frame.linkSize
  cases l.isa <;> simp

theorem resend_base (v : i.layout.Valid i.send) :
    (forResend i).layout.sp.toNat + (upper (forResend i).layout).bytes = i.layout.childSP.toNat := by
  have addr : (forResend i).layout.sp =
      i.layout.sp - BitVec.ofNat 64 (i.layout.own + i.layout.linkBytes + (upper i.layout).bytes) := by
    rw [BitVec.ofNat_add,← BitVec.sub_sub]
    rfl
  have width : (upper (forResend i).layout).bytes = (upper i.layout).bytes := rfl
  rw [width,addr,stack_start v (resend_depth _),child_nat v]
  have fit := (resend_depth i.layout).trans v.stackRoom
  omega

theorem scan_space (v : i.layout.Valid i.send) (g : Space (forResend i).layout i.send code) :
    Space (forResend i).layout i.send (scanLoan i.layout code) := by
  refine ⟨g.offset,g.valid,g.top,g.frame,?_⟩
  rintro q (hit|⟨b,lo,hi,rfl⟩)
  · exact g.text q hit
  have stack := child_stack v b lo hi
  have base := resend_base v
  have top := child_nat v
  have fit := (adjustment i.layout).1.trans v.stackRoom
  have bound := i.layout.sp.isLt
  have off : (i.layout.childSP + BitVec.ofNat 64 b).toNat = i.layout.childSP.toNat + b := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  have up := g.upper_base
  have link : (forResend i).layout.linkBytes = i.layout.linkBytes := rfl
  have start : (forResend i).layout.stack.base.toNat =
      (forResend i).layout.sp.toNat - (forResend i).layout.depth :=
    stack_start g.valid (Nat.le_refl _)
  have bytes : (forResend i).layout.stack.bytes =
      (forResend i).layout.depth + (forResend i).layout.linkBytes := rfl
  have room := g.valid.stackRoom
  constructor
  · unfold Region.Contains
    omega
  · rintro (hit|hit|hit|hit)
    · unfold Region.Contains at hit
      omega
    · exact v.stackState _ ⟨stack,hit⟩
    · exact v.stackScratch _ ⟨stack,hit⟩
    · exact v.stackActions _ ⟨stack,hit⟩

end Discv5.OnWhoareyou
