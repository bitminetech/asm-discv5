import Proofs.Discv5WakeupRISCV64Compute
import Proofs.Discv5ActionRISCV64Reference

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view stack patch_word_outside)
open Discv5.Action.RISCV64 (patch_word_byte)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

theorem save_byte {p : Placement} {s : Machine} {base : Address} (entry : FrameEntry p s base)
    (save : Saved) (values : SavedValues s) (current : Machine) (i : Nat) (fit : i < 8) :
    (pushed p base s save values current).mem[(p.physical (save.address s + BitVec.ofNat 64 i)).toNat]? =
      some (Discv5.Action.littleByte (save.value values) i) := by
  obtain ⟨span, aligned⟩ := saved_span entry save
  have map := entry.platform.contiguous (save.address s) (fun j hj => .inl (span j hj)) aligned i fit
  change (Discv5.Bucket.RISCV64.patchWord (prepared base save.spill current) (p.physical (save.address s))
    (save.value values)).mem[(p.physical (save.address s + BitVec.ofNat 64 i)).toNat]? = _
  rw [map, patch_word_byte _ _ _ _ fit]
  rfl

theorem save_word {p : Placement} {s : Machine} {base : Address} (entry : FrameEntry p s base)
    (save : Saved) (values : SavedValues s) (current : Machine) :
    readWord p (pushed p base s save values current) (save.address s) = save.value values := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit fit
  have within : bit / 8 < 8 := by omega
  have low : bit % 8 < 8 := by omega
  have relation : 8 * (bit / 8) + bit % 8 = bit := by omega
  have octet := congrArg (fun b : BitVec 8 => b.getLsbD (bit % 8))
    (Discv5.IPLAN.RISCV64.mapped_octet (view p (pushed p base s save values current)) (save.address s) (bit / 8) within)
  dsimp only at octet
  rw [BitVec.getLsbD_extractLsb'] at octet
  simp only [low, decide_true, Bool.true_and, relation] at octet
  unfold readWord Discv5.Action.RISCV64.readWord
  rw [octet]
  change (((pushed p base s save values current).mem[(p.physical (save.address s + BitVec.ofNat 64 (bit / 8))).toNat]?).getD (0#8)).getLsbD
    (bit % 8) = _
  rw [save_byte entry save values current _ within]
  simp [Discv5.Action.littleByte, low, relation]

theorem save_address_ne {s : Machine} (one two : Saved) (different : one ≠ two) (i j : Nat)
    (hi : i < 8) (hj : j < 8) : one.address s + BitVec.ofNat 64 i ≠ two.address s + BitVec.ofNat 64 j := by
  intro equal
  unfold Saved.address at equal
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at equal
  have offsets := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp equal)
  have left : one.offset + i < 2^64 := by cases one <;> simp [Saved.offset] <;> omega
  have right : two.offset + j < 2^64 := by cases two <;> simp [Saved.offset] <;> omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt left, Nat.mod_eq_of_lt right] at offsets
  cases one <;> cases two <;> simp_all [Saved.offset] <;> omega

theorem save_other_word {p : Placement} {s : Machine} {base : Address} (entry : FrameEntry p s base)
    (save other : Saved) (different : other ≠ save) (values : SavedValues s) (current : Machine) :
    readWord p (pushed p base s save values current) (other.address s) = readWord p current (other.address s) := by
  obtain ⟨span, aligned⟩ := saved_span entry save
  obtain ⟨otherSpan, _⟩ := saved_span entry other
  unfold readWord Discv5.Action.RISCV64.readWord
  apply mappedBytes_equal
  intro i hi
  change ((pushed p base s save values current).mem[(p.physical (other.address s + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
  have apart : ∀ j < 8, p.physical (other.address s + BitVec.ofNat 64 i) ≠
      p.physical (save.address s) + BitVec.ofNat 64 j := by
    intro j hj
    rw [← entry.platform.contiguous (save.address s) (fun k hk => .inl (span k hk)) aligned j hj]
    intro equal
    have addresses := entry.platform.writeDistinct _ _ (.inl (otherSpan i hi)) (.inl (span j hj)) equal
    exact save_address_ne other save different i j hi hj addresses
  change ((Discv5.Bucket.RISCV64.patchWord (prepared base save.spill current) (p.physical (save.address s))
    (save.value values)).mem[(p.physical (other.address s + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
  rw [patch_word_outside apart]
  rfl


theorem prologue_saved_word {p : Placement} {s : Machine} {base : Address} (entry : FrameEntry p s base)
    (values : SavedValues s) (save : Saved) :
    readWord p (prologueState p base s values) (save.address s) = save.value values := by
  cases save
  · unfold prologueState
    rw [save_other_word entry .scratch .link (by decide), save_other_word entry .state .link (by decide),
      save_other_word entry .minimum .link (by decide), save_word entry]
  · unfold prologueState
    rw [save_other_word entry .scratch .minimum (by decide), save_other_word entry .state .minimum (by decide), save_word entry]
  · unfold prologueState
    rw [save_other_word entry .scratch .state (by decide), save_word entry]
  · unfold prologueState
    exact save_word entry _ _ _

theorem prepared_saved_word {p : Placement} {s : Machine} {base : Address} (entry : FrameEntry p s base)
    (values : SavedValues s) (save : Saved) :
    readWord p (preparedState p base s values) (save.address s) = save.value values := by
  have same : (preparedState p base s values).mem = (prologueState p base s values).mem := advance_mem _ _ _ _ _ _
  have word : readWord p (preparedState p base s values) (save.address s) =
      readWord p (prologueState p base s values) (save.address s) := by
    simp [readWord, Discv5.Action.RISCV64.readWord, same_view same]
  exact word.trans (prologue_saved_word entry values save)

end Discv5.Wakeup.RISCV64
