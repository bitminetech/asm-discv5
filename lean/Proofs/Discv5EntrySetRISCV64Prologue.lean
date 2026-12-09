import Proofs.Discv5EntrySetRISCV64Memory
import Proofs.Discv5BucketRISCV64Spills

noncomputable section

namespace Discv5.EntrySet.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view patchWord savedGpr run_store_word patch_word_outside add_immediate)
open Discv5.CandidateFind.RISCV64 (executeScalar)
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.StoreBE.RISCV64 (patchRAM)

abbrev saveIndex := Discv5.Bucket.RISCV64.saveIndex
abbrev snapshot := Discv5.Bucket.RISCV64.snapshot
abbrev spillSlot := Discv5.Bucket.RISCV64.slotAddress

theorem stack_nat {place : Placement} {s : Machine} {base : Address} (entry : Entry place s base) :
    (stack s).base.toNat = (stackPointer s).toNat - 112 :=
  BitVec.toNat_sub_of_le (show 112 ≤ (stackPointer s).toNat by have h := entry.stackBelow; omega)

theorem stack_valid {place : Placement} {s : Machine} {base : Address} (entry : Entry place s base) :
    (stack s).Valid := by
  change (stack s).base.toNat + 112 ≤ 2 ^ 64
  rw [stack_nat entry]
  have bound := (stackPointer s).isLt
  have low := (show 112 ≤ (stackPointer s).toNat by have h := entry.stackBelow; omega)
  omega

theorem spill_slot {place : Placement} {s : Machine} {base : Address} (entry : Entry place s base)
    (i : Nat) (fit : i < 13) : Span (stack s) (spillSlot s i) 8 ∧ (spillSlot s i).toNat % 8 = 0 := by
  have valid := stack_valid entry
  change (stack s).base.toNat + 112 ≤ 2^64 at valid
  constructor
  · intro j hj
    change (stack s).Contains ((stack s).base + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    simp only [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 8 * i + j < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show (stack s).base.toNat + (8 * i + j) < 2 ^ 64 by omega)]
    change (stack s).base.toNat ≤ (stack s).base.toNat + (8 * i + j) ∧
      (stack s).base.toNat + (8 * i + j) < (stack s).base.toNat + 112
    omega
  · change ((stack s).base + BitVec.ofNat 64 (8 * i)).toNat % 8 = 0
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 8 * i < 2^64 by omega),
      Nat.mod_eq_of_lt (show (stack s).base.toNat + 8 * i < 2^64 by omega), stack_nat entry]
    have align := entry.stackAligned
    have low := (show 112 ≤ (stackPointer s).toNat by have h := entry.stackBelow; omega)
    omega

abbrev spillMemory := Discv5.Bucket.RISCV64.spillMemory
abbrev allocation := Discv5.Bucket.RISCV64.allocation
abbrev slotPC := Discv5.Bucket.RISCV64.slotPC
abbrev pushState := Discv5.Bucket.RISCV64.pushState

theorem spill_frame {place : Placement} {s : Machine} {base : Address}
    (entry : Entry place s base) (n : Nat) (fit : n ≤ 13) : Frame place s (spillMemory place s n) := by
  induction n with
  | zero => exact .refl place s
  | succ n ih =>
    obtain ⟨span, aligned⟩ := spill_slot entry n (by omega)
    exact (ih (by omega)).patchWord entry (snapshot s n) (fun i hi => ⟨stack s,by simp [writeRegions],span i hi⟩) aligned

theorem prologue_frame {place : Placement} {s : Machine} {base : Address}
    (entry : Entry place s base) (n : Nat) (fit : n ≤ 13) : Frame place s (pushState place s base n) := by
  induction n with
  | zero =>
    exact (((Frame.refl place s).put .nextPC _ (by decide)).put .x2 _ (by decide)).put .PC _ (by decide)
  | succ n ih =>
    obtain ⟨span, aligned⟩ := spill_slot entry n (by omega)
    exact (((ih (by omega)).put .nextPC _ (by decide)).patchWord entry (snapshot s n) (fun i hi => ⟨stack s,by simp [writeRegions],span i hi⟩) aligned).put .PC _ (by decide)


/-- Saving callee registers cannot change a readable byte outside the stack. -/
theorem spill_preserves_readable {place : Placement} {s : Machine} {base a : Address}
    (entry : Entry place s base) (readable : Readable s a) (away : ¬(stack s).Contains a)
    (n : Nat) (fit : n ≤ 13) :
    (view place (spillMemory place s n)).byteAt a = (view place s).byteAt a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨span, aligned⟩ := spill_slot entry n (by omega)
    have owned : ∀ i < 8, Writable s (spillSlot s n + BitVec.ofNat 64 i) :=
      fun i hi => ⟨stack s, by simp [writeRegions], span i hi⟩
    have apart (i : Nat) (hi : i < 8) : place.physical a ≠ place.physical (spillSlot s n) + BitVec.ofNat 64 i := by
      rw [← entry.platform.contiguous _ owned aligned i hi]
      apply Ne.symm
      apply entry.platform.backingSeparate _ _ ?_ (owned i hi) (.inl readable)
      intro eq
      exact away (eq ▸ span i hi)
    have unchanged := patch_word_outside (s := spillMemory place s n)
      (physical := place.physical (spillSlot s n)) (value := snapshot s n) (addr := place.physical a) apart
    apply Eq.trans _ (ih (by omega))
    exact congrArg (fun b : Option (BitVec 8) => b.getD 0) unchanged

theorem push_preserves_readable {place : Placement} {s : Machine} {base a : Address}
    (entry : Entry place s base) (readable : Readable s a) (away : ¬(stack s).Contains a)
    (n : Nat) (fit : n ≤ 13) :
    (view place (pushState place s base n)).byteAt a = (view place s).byteAt a := by
  have same := Discv5.Bucket.RISCV64.push_mem place s base n
  change ((pushState place s base n).mem[(place.physical a).toNat]?).getD 0 = _
  rw [same]
  exact spill_preserves_readable entry readable away n fit

theorem allocate_stack {place : Placement} {s : Machine} {base : Address} (entry : Entry place s base) :
    Replay base (link s) s [observe s (sitePC base 0) (siteAt 0)] (allocation s base) := by
  let next := put s .nextPC (base + 2#64)
  have sr : next.regs.get? .x2 = some (stackPointer s) :=
    (read_put_other _ _ _ _ (by decide)).trans entry.stackReg
  have readSP : (rX_bits (.Regidx 2#5)).run next = .ok (stackPointer s) next := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read next .x2 (stackPointer s) sr]
  have effect : (executeScalar (.ITYPE (-112, .Regidx 2, .Regidx 2, .ADDI))).run next =
      .ok (.Retire_Success ()) (put next .x2 (stack s).base) := by
    apply add_immediate _ _ _ _ readSP
    change (wX_bits (.Regidx 2) (stackPointer s + (-112#64))).run next = _
    rw [← BitVec.sub_eq_add_neg]
    rfl
  have nextPC : (put next .x2 (stack s).base).regs.get? .nextPC = some (base + 2#64) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 (siteAt 0).offset) := by
    change s.regs.get? .PC = some (base + 0#64)
    rw [BitVec.add_zero]
    exact entry.pc
  have execute : (executeScalar (siteAt 0).scalar).run
      (put s .nextPC (base + BitVec.ofNat 64 (siteAt 0).offset +
        BitVec.ofNat 64 (siteAt 0).encoding.width)) =
      .ok (.Retire_Success ()) (put next .x2 (stack s).base) := by
    change (executeScalar (.ITYPE (-112, .Regidx 2, .Regidx 2, .ADDI))).run
      (put s .nextPC (base + 0#64 + 2#64)) = _
    rw [BitVec.add_zero]
    exact effect
  exact retire_at 0 entry (Frame.refl place s) pc execute nextPC


end Discv5.EntrySet.RISCV64
