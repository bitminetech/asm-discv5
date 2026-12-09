import Proofs.Discv5IPFitsRISCV64ChildCallSafety

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
namespace Discv5.IPFits.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement Access observe)

theorem exit_trace_length (initial : Machine) (base : Address) : (exitTrace initial base).length = 15 := by
  simp [exitTrace, restoreTrace]

theorem exit_trace_data {p : Placement} {initial : Machine} {base : Address} (entry : Entry p initial base) :
    ∀ event ∈ exitTrace initial base,
      (∀ a w, event.read = some (a, w) → w = 8 ∧ ∀ i < w, (stack initial).Contains (a + BitVec.ofNat 64 i) ∧ p.readable (a + BitVec.ofNat 64 i)) ∧
      event.write = none := by
  intro event member
  simp only [exitTrace, List.mem_append] at member
  rcases member with restores | final
  · simp only [restoreTrace, List.mem_map] at restores
    obtain ⟨index, _, rfl⟩ := restores
    have fit : index.val < 13 := index.isLt
    have op := (restore_opcode index.val fit ⟨94 + index.val, by omega⟩ rfl).2.2
    constructor
    · intro a w read
      change (observe (restorePC base index.val) (siteAt ⟨94 + index.val, by omega⟩) (slotAddress initial index.val)).read = some (a, w) at read
      simp only [observe, op, Option.some.injEq, Prod.mk.injEq] at read
      obtain ⟨rfl, rfl⟩ := read.symm
      refine ⟨rfl, ?_⟩
      intro i hi
      have own := (spill_slot entry index.val fit).1 i hi
      exact ⟨own, entry.platform.readGrant _ (.inr own)⟩
    · change (observe (restorePC base index.val) (siteAt ⟨94 + index.val, by omega⟩) (slotAddress initial index.val)).write = none
      simp only [observe, op]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at final
    rcases final with rfl | rfl <;> constructor
    all_goals first | (intro a w h; cases h) | rfl


theorem entry_trace_length (p : Placement) (initial : Machine) (base : Address) :
    ([observed initial base (siteAt 0)] ++ spillTrace p initial base 13 (by decide)).length = 14 := by
  simp [spillTrace]

private theorem spill_immediate (number : Nat) (small : number < 2048) :
    (BitVec.ofNat 12 number).signExtend 64 = BitVec.ofNat 64 number := by
  have lb : (BitVec.ofNat 12 number).msb = false := by
    have reduced : (BitVec.ofNat 12 number).toNat = number := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    apply Bool.eq_false_iff.mpr
    intro high
    have ge := BitVec.msb_eq_true_iff_two_mul_ge.mp high
    rw [reduced] at ge
    omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false lb]
  exact BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)

theorem entry_trace_data {p : Placement} {initial : Machine} {base : Address} (entry : Entry p initial base) :
    ∀ event ∈ ([observed initial base (siteAt 0)] ++ spillTrace p initial base 13 (by decide)),
      (∀ a w, event.write = some (a, w) → w = 8 ∧ ∀ i < w, (stack initial).Contains (a + BitVec.ofNat 64 i) ∧ p.writable (a + BitVec.ofNat 64 i)) ∧
      event.read = none := by
  intro event member
  simp only [List.mem_append, List.mem_singleton] at member
  rcases member with rfl | spills
  · constructor
    · intro a w h
      cases h
    · rfl
  · simp only [spillTrace, List.mem_map] at spills
    obtain ⟨index, _, rfl⟩ := spills
    have fit : index.val < 13 := index.isLt
    have op := (spill_opcode index.val fit ⟨index.val + 1, by omega⟩ rfl).2.2
    have addr : effectiveAddress (pushState p initial base index.val) (siteAt ⟨index.val + 1, by omega⟩) = slotAddress initial index.val := by
      unfold effectiveAddress
      rw [op]
      change (((pushState p initial base index.val).regs.get? .x2).getD 0) +
        (BitVec.ofNat 12 (8 * index.val)).signExtend 64 = slotAddress initial index.val
      rw [push_sp, Option.getD_some, spill_immediate (8 * index.val) (by omega)]
      rfl
    constructor
    · intro a w write
      change (observe (slotPC base index.val) (siteAt ⟨index.val + 1, by omega⟩)
        (effectiveAddress (pushState p initial base index.val) (siteAt ⟨index.val + 1, by omega⟩))).write = some (a, w) at write
      simp only [observe, op, addr, Option.some.injEq, Prod.mk.injEq] at write
      obtain ⟨rfl, rfl⟩ := write.symm
      refine ⟨rfl, ?_⟩
      intro i hi
      have own := (spill_slot entry index.val fit).1 i hi
      exact ⟨own, entry.platform.writeGrant _ own⟩
    · change (observe (slotPC base index.val) (siteAt ⟨index.val + 1, by omega⟩)
        (effectiveAddress (pushState p initial base index.val) (siteAt ⟨index.val + 1, by omega⟩))).read = none
      simp only [observe, op]

end Discv5.IPFits.RISCV64
