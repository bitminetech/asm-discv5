import Proofs.Discv5ActionRISCV64Memory

noncomputable section

namespace Discv5.Action.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer slotAddress spillMemory pushState push_mem patch_word_outside)

set_option maxRecDepth 15000

theorem buffer_valid {p : Placement} {extent : Nat} {s : Machine} {base : Address} (entry : Entry p extent s base) :
    (bufferLoan p s).Valid := by
  unfold bufferLoan
  rw [entry.capacityHeader]
  exact entry.bufferValid

theorem header_fits {p : Placement} {extent : Nat} {s : Machine} {base : Address} (entry : Entry p extent s base) :
    bufferHeader + used p s ≤ capacity p s := by rw [entry.capacityHeader]; exact entry.usedFits

theorem region_span {region : Region} (valid : region.Valid) {off n : Nat} (fit : off + n ≤ region.size) :
    Span region (region.base + BitVec.ofNat 64 off) n := by
  intro j small
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  change region.base.toNat + region.size ≤ 2^64 at valid
  change region.base.toNat ≤ (region.base + BitVec.ofNat 64 (off+j)).toNat ∧
    (region.base + BitVec.ofNat 64 (off+j)).toNat < region.base.toNat + region.size
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off+j < 2^64 by omega),
    Nat.mod_eq_of_lt (show region.base.toNat + (off+j) < 2^64 by omega)]
  omega

theorem context_span {p : Placement} {extent : Nat} {s : Machine} {base : Address} (entry : Entry p extent s base) :
    Span (scratchLoan s) (scratchField s) 8 := by
  have bound := entry.contextValid
  have good : (scratchLoan s).Valid := by
    change (argScratch s + 16#64).toNat + 8 ≤ 2^64
    rw [BitVec.toNat_add]
    change ((argScratch s).toNat + 16) % 2^64 + 8 ≤ 2^64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  simpa using region_span good (off := 0) (n := 8) (by change 0 + 8 ≤ 8; decide)

theorem header_span {p : Placement} {extent : Nat} {s : Machine} {base : Address} (entry : Entry p extent s base) :
    Span (bufferLoan p s) (buffer p s) 8 := by
  have fit : 0 + 8 ≤ (bufferLoan p s).size := by
    have cap := header_fits entry
    change 24 + used p s ≤ capacity p s at cap
    change 0 + 8 ≤ capacity p s
    omega
  simpa using region_span (buffer_valid entry) fit

theorem count_span {p : Placement} {extent : Nat} {s : Machine} {base : Address} (entry : Entry p extent s base) :
    Span (bufferLoan p s) (countField p s) 8 := by
  have cap := header_fits entry
  change 24 + used p s ≤ capacity p s at cap
  exact region_span (buffer_valid entry) (off := 16) (n := 8) (by change 24 ≤ capacity p s; omega)

theorem aligned_offset {b : Address} {off : Nat} (bound : b.toNat + off < 2^64)
    (baseAlign : b.toNat % 8 = 0) (offsetAlign : off % 8 = 0) :
    (b + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2^64 by omega), Nat.mod_eq_of_lt bound]
  omega

theorem context_aligned {p : Placement} {extent : Nat} {s : Machine} {base : Address} (entry : Entry p extent s base) :
    (scratchField s).toNat % 8 = 0 := by
  have fit := entry.contextValid
  exact aligned_offset (off := 16) (by omega) entry.scratchAligned (by decide)

theorem count_aligned {p : Placement} {extent : Nat} {s : Machine} {base : Address} (entry : Entry p extent s base) :
    (countField p s).toNat % 8 = 0 := by
  have fit := buffer_valid entry
  have enough := header_fits entry
  change (buffer p s).toNat + capacity p s ≤ 2^64 at fit
  change 24 + used p s ≤ capacity p s at enough
  exact aligned_offset (off := 16) (by omega) entry.bufferAligned (by decide)

theorem spill_outside {p : Placement} {extent : Nat} {s : Machine} {base phys : Address}
    (entry : Entry p extent s base) (n : Nat) (fit : n ≤ 13)
    (away : ∀ a, (stack s).Contains a → p.physical a ≠ phys) :
    (spillMemory p s n).mem[phys.toNat]? = s.mem[phys.toNat]? := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨span, align⟩ := spill_slot entry n (by omega)
    unfold spillMemory
    rw [patch_word_outside, ih (by omega)]
    intro j fitByte same
    have normalized := entry.platform.contiguous _ (fun i hi => .inl (span i hi)) align j fitByte
    exact away _ (span j fitByte) (normalized.trans same.symm)

theorem push_data {p : Placement} {extent : Nat} {s : Machine} {base a : Address}
    (entry : Entry p extent s base) (n : Nat) (fit : n ≤ 13)
    (outside : ∀ j < 8, ∀ b, (stack s).Contains b → p.physical b ≠ p.physical (a + BitVec.ofNat 64 j)) :
    readWord p (pushState p s base n) a = readWord p s a := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit bitFits
  have byteFits : bit / 8 < 8 := by omega
  have inByte : bit % 8 < 8 := by omega
  have split : 8 * (bit / 8) + bit % 8 = bit := by omega
  have left := congrArg (fun b : BitVec 8 => b.getLsbD (bit % 8))
    (Discv5.IPLAN.RISCV64.mapped_octet (view p (pushState p s base n)) a (bit / 8) byteFits)
  have right := congrArg (fun b : BitVec 8 => b.getLsbD (bit % 8))
    (Discv5.IPLAN.RISCV64.mapped_octet (view p s) a (bit / 8) byteFits)
  dsimp only at left right
  rw [BitVec.getLsbD_extractLsb'] at left right
  simp only [inByte, decide_true, Bool.true_and, split] at left right
  unfold readWord
  rw [left, right]
  let physical := p.physical (a + BitVec.ofNat 64 (bit / 8))
  change ((pushState p s base n).mem[physical.toNat]?.getD (0#8)).getLsbD (bit % 8) =
    (s.mem[physical.toNat]?.getD (0#8)).getLsbD (bit % 8)
  rw [push_mem, spill_outside entry n fit (outside _ byteFits)]

theorem push_scratch {p : Placement} {extent : Nat} {s : Machine} {base : Address} (entry : Entry p extent s base) :
    readWord p (pushState p s base 13) (scratchField s) = buffer p s := by
  apply push_data entry 13 (by decide)
  intro j fit b stk
  exact Ne.symm (entry.platform.readBlind _ b (.inr (context_span entry j fit)) (.inl stk))

theorem push_buffer {p : Placement} {extent : Nat} {s : Machine} {base a : Address} (entry : Entry p extent s base)
    (span : Span (bufferLoan p s) a 8) : readWord p (pushState p s base 13) a = readWord p s a := by
  apply push_data entry 13 (by decide)
  intro i fit b stk same
  have h := entry.platform.writeDistinct b _ (.inl stk) (.inr (span i fit)) same
  exact (entry.stackApart b stk).2.2 (h.symm ▸ span i fit)

end Discv5.Action.RISCV64
