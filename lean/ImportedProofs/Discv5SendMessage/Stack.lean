import ImportedProofs.Discv5SendMessage.Bounds

namespace Discv5.SendMessage.Layout

open Crypto.Baseline (Address Region)

variable {l : Layout} {i : Input}

theorem depth_exact (l : Layout) :
    l.depth = match l.isa with | .arm64 => 4080 | .x86_64 => 4048 | .riscv64 => 4176 := by
  cases l with
  | mk st sc act origin off isa sp => cases isa <;> rfl

theorem adjustment (l : Layout) :
    l.own + l.linkBytes ≤ l.depth ∧ l.linkBytes ≤ l.own ∧
    (l.own + l.linkBytes) % 16 = 0 := by
  cases l with
  | mk st sc act origin off isa sp =>
    cases isa <;> simp [own,linkBytes,depth,frame,PacketEncode.Frame.depth,PacketEncode.Frame.linkSize]

variable (v : l.Valid i)
include v

theorem child_nat : l.childSP.toNat = l.sp.toNat - (l.own + l.linkBytes) := by
  have limit := (adjustment l).1.trans v.stackRoom
  have word := l.sp.isLt
  rw [childSP,BitVec.toNat_sub_of_le]
  · rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · rw [BitVec.le_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact limit

theorem frame_valid : l.frame.Valid := by
  have lo := v.stackRoom
  have hi := v.stackTop
  have align := v.stackAlign
  have adj := (adjustment l).2.2
  unfold depth at lo
  change PacketEncode.Frame.Valid ⟨l.isa,l.childSP⟩
  constructor
  · change l.frame.depth ≤ l.childSP.toNat
    rw [child_nat v]
    omega
  · change l.childSP.toNat + l.linkBytes ≤ 2^64
    rw [child_nat v]
    omega
  · change l.childSP.toNat % 16 = l.linkBytes
    rw [child_nat v]
    omega

theorem frame_stack : Within l.frame.stack l.stack := by
  have ok := frame_valid v
  have byteEq : l.frame.stack.bytes = l.frame.depth + l.linkBytes := rfl
  have stackBytes : l.stack.bytes = l.depth + l.linkBytes := rfl
  have lo : l.frame.stack.base = l.stack.base := by
    change (l.sp - BitVec.ofNat 64 (l.own + l.linkBytes)) - BitVec.ofNat 64 l.frame.depth =
      l.sp - BitVec.ofNat 64 (l.own + l.linkBytes + l.frame.depth)
    rw [BitVec.sub_sub,← BitVec.ofNat_add]
  refine ⟨ok.stack_valid,?_⟩
  intro x member
  have enough : l.frame.depth ≤ l.depth := by unfold depth; omega
  unfold Region.Contains at *
  rw [lo] at member
  omega

end Discv5.SendMessage.Layout
