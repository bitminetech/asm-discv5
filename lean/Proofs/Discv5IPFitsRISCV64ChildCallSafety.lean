import Proofs.Discv5IPFitsRISCV64ChildBounds

namespace Discv5.IPFits.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

theorem candidate_lan_call_safety {p : Placement} {initial s t : Machine} {base : Address}
    {trace : List Discv5.IPLAN.RISCV64.Observation}
    (entry : Entry p initial base) (cursor : Cursor p initial base 35 s)
    (candidate : s.regs.get? .x10 = some (candidateBase initial))
    (run : Discv5.IPLAN.RISCV64.Completed (enterLAN s base) t trace) :
    trace.length ≤ 33 ∧ ∀ event ∈ trace, ∀ a w, event.read = some (a, w) →
      (w = 1 ∨ w = 8) ∧ (w = 8 → a.toNat % 8 = 0) ∧
      ∀ i < w, InputData p initial (a + BitVec.ofNat 64 i) ∧ p.readable (a + BitVec.ofNat 64 i) := by
  have child := candidate_lan_entry entry cursor candidate
  have ptr : (enterLAN s base).regs.get? .x10 = some (candidateBase initial) := written_read _ _ (by decide) (by decide) (by decide) candidate
  have endpoint : Discv5.IPLAN.RISCV64.endpoint (enterLAN s base) = candidateBase initial := by simp [Discv5.IPLAN.RISCV64.endpoint, ptr]
  have loan : ∀ a, (Discv5.IPLAN.RISCV64.input (Discv5.IPLAN.RISCV64.endpoint (enterLAN s base))).Contains a → InputData p initial a := by
    rw [endpoint]
    intro a inside
    exact .inr (.inl (by simpa [Discv5.IPLAN.RISCV64.input, candidateLoan] using inside))
  exact ⟨lan_child_bound child run, lan_child_reads entry child loan run⟩

theorem slot_lan_call_safety {p : Placement} {initial s t : Machine} {base : Address}
    {trace : List Discv5.IPLAN.RISCV64.Observation}
    (entry : Entry p initial base) (cursor : Cursor p initial base 71 s)
    (i : Nat) (within : i < slots) (pointer : s.regs.get? .x10 = some (slotBase p initial i + 72#64))
    (familySame : mappedBytes (view p initial) (slotBase p initial i + 80#64) 8 =
      mappedBytes (view p initial) (candidateBase initial + 8#64) 8)
    (run : Discv5.IPLAN.RISCV64.Completed (enterSlotLAN s base) t trace) :
    trace.length ≤ 33 ∧ ∀ event ∈ trace, ∀ a w, event.read = some (a, w) →
      (w = 1 ∨ w = 8) ∧ (w = 8 → a.toNat % 8 = 0) ∧
      ∀ j < w, InputData p initial (a + BitVec.ofNat 64 j) ∧ p.readable (a + BitVec.ofNat 64 j) := by
  have child := slot_lan_entry entry cursor i within pointer familySame
  have ptr : (enterSlotLAN s base).regs.get? .x10 = some (slotBase p initial i + 72#64) := written_read _ _ (by decide) (by decide) (by decide) pointer
  have endpoint : Discv5.IPLAN.RISCV64.endpoint (enterSlotLAN s base) = slotBase p initial i + 72#64 := by simp [Discv5.IPLAN.RISCV64.endpoint, ptr]
  have loan : ∀ a, (Discv5.IPLAN.RISCV64.input (Discv5.IPLAN.RISCV64.endpoint (enterSlotLAN s base))).Contains a → InputData p initial a := by
    rw [endpoint]
    exact (slot_lan_geometry entry i within).2.2
  exact ⟨lan_child_bound child run, lan_child_reads entry child loan run⟩

theorem prefix_call_safety {p : Placement} {initial s t : Machine} {base : Address}
    {trace : List Discv5.Model.PrefixEqual.RISCV64.Observation}
    (entry : Entry p initial base) (cursor : Cursor p initial base 63 s) (i : Nat) (within : i < slots)
    (plen : Address) (bits : plen.toNat ≤ 128)
    (left : s.regs.get? .x10 = some (slotBase p initial i + 88#64))
    (right : s.regs.get? .x11 = some (candidateBase initial + 16#64))
    (count : s.regs.get? .x12 = some plen)
    (run : Discv5.Requirements.PrefixEqual.RISCV64.Completed (enterPrefix s base) t trace) :
    trace.length ≤ 156 ∧ ∀ event ∈ trace, ∀ a, event.data = some a → InputData p initial a ∧ p.readable a := by
  have child := prefix_child_entry entry cursor i within plen bits left right count
  have hl : (enterPrefix s base).regs.get? .x10 = some (slotBase p initial i + 88#64) := written_read _ _ (by decide) (by decide) (by decide) left
  have hr : (enterPrefix s base).regs.get? .x11 = some (candidateBase initial + 16#64) := written_read _ _ (by decide) (by decide) (by decide) right
  have hc : (enterPrefix s base).regs.get? .x12 = some plen := written_read _ _ (by decide) (by decide) (by decide) count
  have childBits : Discv5.Requirements.PrefixEqual.RISCV64.bits (enterPrefix s base) ≤ 128 := by
    simpa [Discv5.Requirements.PrefixEqual.RISCV64.bits, Discv5.Model.PrefixEqual.RISCV64.remaining, hc] using bits
  have loan := prefix_call_loans entry i within plen bits hl hr hc
  exact ⟨prefix_child_bound child childBits run, prefix_child_reads entry child loan run⟩

end Discv5.IPFits.RISCV64
