import ImportedProofs.Discv5SendMessage.Finish

namespace Discv5.SendMessage.Layout

open Crypto.Baseline (Address Region)
open PacketEncode (SameBytes)

def saveDepth (l : Layout) : Nat :=
  match l.isa with | .arm64 => 96 | .x86_64 => 48 | .riscv64 => 112

/-- Callee-saved words and, for x86, the incoming return address.
    The two argument spills are below this interval. -/
def savedArea (l : Layout) : Region :=
  ⟨l.sp - BitVec.ofNat 64 l.saveDepth,l.saveDepth + l.linkBytes⟩

theorem save_room (l : Layout) : l.saveDepth ≤ l.own := by
  unfold saveDepth own
  cases l.isa <;> decide

variable {l : Layout} {i : Input} (v : l.Valid i)
include v

theorem stack_start {n : Nat} (fit : n ≤ l.depth) :
    (l.sp - BitVec.ofNat 64 n).toNat = l.sp.toNat - n := by
  have bound := fit.trans v.stackRoom
  have width := l.sp.isLt
  rw [BitVec.toNat_sub_of_le]
  · rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · rw [BitVec.le_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact bound

theorem saved_start : l.savedArea.base.toNat = l.sp.toNat - l.saveDepth :=
  stack_start v ((save_room l).trans (Nat.le_trans (Nat.le_add_right _ _) (adjustment l).1))

theorem saved_stack : Within l.savedArea l.stack := by
  have start := saved_start v
  have low : l.stack.base.toNat = l.sp.toNat - l.depth := stack_start v (Nat.le_refl _)
  have top := v.stackTop
  have fit := v.stackRoom
  have adj := (adjustment l).1
  have size : l.savedArea.bytes = l.saveDepth + l.linkBytes := rfl
  have bytes : l.stack.bytes = l.depth + l.linkBytes := rfl
  have room := save_room l
  constructor
  · unfold Region.Valid
    omega
  · intro x inside
    unfold Region.Contains at *
    omega

theorem saved_child : l.savedArea.Disjoint l.frame.stack := by
  have start := saved_start v
  have low : l.frame.stack.base.toNat + l.frame.depth = l.childSP.toNat :=
    (frame_valid v).low_address
  have bytes : l.frame.stack.bytes = l.frame.depth + l.linkBytes := rfl
  have child := child_nat v
  have fit := v.stackRoom
  have adj := (adjustment l).1
  have room := save_room l
  intro x inside
  unfold Region.Contains at *
  omega

theorem saved_encoder {code : Address → Prop} {m n : Arm64.Memory} {count status : Word}
    (run : EncoderResult l i count (encoderLoan l code) m n status) :
    SameBytes m n l.savedArea := by
  have keep := saved_stack v
  apply encoder_keeps run keep.1 (fun a h => .inl (keep.2 a h))
  rintro a saved (st|head|out)
  · exact saved_child v a ⟨saved,st⟩
  · exact v.stackScratch a ⟨keep.2 a saved,(header_region v).2.2 a head⟩
  · exact v.stackScratch a ⟨keep.2 a saved,(output_region v).2.1.2 a out⟩

end Discv5.SendMessage.Layout
