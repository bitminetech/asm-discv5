import Proofs.Discv5CandidateInsertRISCV64Memory
import Proofs.Discv5BucketRISCV64Spills

noncomputable section

namespace Discv5.CandidateInsert.RISCV64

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
    (callerStack s).base.toNat = (stackPointer s).toNat - 112 :=
  BitVec.toNat_sub_of_le (show 112 ≤ (stackPointer s).toNat by have h := entry.stackBelow; omega)

theorem stack_valid {place : Placement} {s : Machine} {base : Address} (entry : Entry place s base) :
    (callerStack s).Valid := by
  change (callerStack s).base.toNat + 112 ≤ 2 ^ 64
  rw [stack_nat entry]
  have bound := (stackPointer s).isLt
  have low := (show 112 ≤ (stackPointer s).toNat by have h := entry.stackBelow; omega)
  omega

theorem spill_slot {place : Placement} {s : Machine} {base : Address} (entry : Entry place s base)
    (i : Nat) (fit : i < 13) : Span (callerStack s) (spillSlot s i) 8 ∧ (spillSlot s i).toNat % 8 = 0 := by
  have valid := stack_valid entry
  change (callerStack s).base.toNat + 112 ≤ 2^64 at valid
  constructor
  · intro j hj
    change (callerStack s).Contains ((callerStack s).base + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    simp only [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 8 * i + j < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show (callerStack s).base.toNat + (8 * i + j) < 2 ^ 64 by omega)]
    change (callerStack s).base.toNat ≤ (callerStack s).base.toNat + (8 * i + j) ∧
      (callerStack s).base.toNat + (8 * i + j) < (callerStack s).base.toNat + 112
    omega
  · change ((callerStack s).base + BitVec.ofNat 64 (8 * i)).toNat % 8 = 0
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 8 * i < 2^64 by omega),
      Nat.mod_eq_of_lt (show (callerStack s).base.toNat + 8 * i < 2^64 by omega), stack_nat entry]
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
    exact (ih (by omega)).patchWord entry (snapshot s n) (fun i hi => .inl (span i hi)) aligned

theorem prologue_frame {place : Placement} {s : Machine} {base : Address}
    (entry : Entry place s base) (n : Nat) (fit : n ≤ 13) : Frame place s (pushState place s base n) := by
  induction n with
  | zero =>
    exact (((Frame.refl place s).put .nextPC _ (by decide)).put .x2 _ (by decide)).put .PC _ (by decide)
  | succ n ih =>
    obtain ⟨span, aligned⟩ := spill_slot entry n (by omega)
    exact (((ih (by omega)).put .nextPC _ (by decide)).patchWord entry (snapshot s n) (fun i hi => .inl (span i hi)) aligned).put .PC _ (by decide)


theorem allocate_stack {place : Placement} {s : Machine} {base : Address} (entry : Entry place s base) :
    Replay base (link s) s [observation s base 0] (allocation s base) := by
  let next := put s .nextPC (base + 2#64)
  have sr : next.regs.get? .x2 = some (stackPointer s) :=
    (read_put_other _ _ _ _ (by decide)).trans entry.stackReg
  have readSP : (rX_bits (.Regidx 2#5)).run next = .ok (stackPointer s) next := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read next .x2 (stackPointer s) sr]
  have effect : (executeScalar (.ITYPE (-112, .Regidx 2, .Regidx 2, .ADDI))).run next =
      .ok (.Retire_Success ()) (put next .x2 (callerStack s).base) := by
    apply add_immediate _ _ _ _ readSP
    change (wX_bits (.Regidx 2) (stackPointer s + (-112#64))).run next = _
    rw [← BitVec.sub_eq_add_neg]
    rfl
  have nextPC : (put next .x2 (callerStack s).base).regs.get? .nextPC = some (base + 2#64) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 (siteAt 0).offset) := by
    change s.regs.get? .PC = some (base + 0#64)
    rw [BitVec.add_zero]
    exact entry.pc
  have execute : (executeScalar (siteAt 0).scalar).run
      (put s .nextPC (base + BitVec.ofNat 64 (siteAt 0).offset +
        BitVec.ofNat 64 (siteAt 0).encoding.width)) =
      .ok (.Retire_Success ()) (put next .x2 (callerStack s).base) := by
    change (executeScalar (.ITYPE (-112, .Regidx 2, .Regidx 2, .ADDI))).run
      (put s .nextPC (base + 0#64 + 2#64)) = _
    rw [BitVec.add_zero]
    exact effect
  exact retire_at entry (Frame.refl place s) 0 pc execute nextPC


end Discv5.CandidateInsert.RISCV64
