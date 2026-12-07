import Proofs.Discv5ResultRecordRISCV64Step

namespace Discv5.Model.ResultRecord.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.Reference.ResultRecord
open Discv5.LoadBE.RISCV64 (Machine Site)

set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false in
theorem call_run {mapping : LinuxMapping} {s : Machine} {context table : Region}
    (env : ReplayEnvironment mapping s (pc s) context table)
    (entry : Cursor s (pc s) 0 s)
    (scratchReg : s.regs.get? .x10 = some (scratch s))
    (selectorReg : s.regs.get? .x11 = some (selected s))
    (linkReg : s.regs.get? .x1 = some (link s))
    (linkAligned : Sail.BitVec.access (link s) 0 = 0#1)
    (localReads : selected s = 0#64 →
      authorizes context table (scratch s + 8#64) 8 ∧ (scratch s + 8#64).toNat % 8 = 0 ∧
      authorizes context table (stateBase mapping s + 184#64) 8 ∧
        (stateBase mapping s + 184#64).toNat % 8 = 0)
    (slotRead : selected s ≠ 0#64 →
      authorizes context table (selected s + 136#64) 8 ∧ (selected s + 136#64).toNat % 8 = 0) :
    ∃ t, FramedReplay (pc s) s (callTrace mapping s) t ∧
      t.regs.get? .PC = some (link s) ∧
      t.regs.get? .x10 = some (outcome mapping s).1 ∧
      t.regs.get? .x11 = some (outcome mapping s).2 := by
  let base := pc s
  have h0 := branch0 env entry _ selectorReg
  by_cases localRecord : selected s = 0#64
  · have notTaken : ¬ selected s ≠ 0#64 := fun nonzero => nonzero localRecord
    simp only [if_neg notTaken] at h0
    let a := advanced base 0 s
    have c0 : Cursor s base 1 a := h0.2
    have a10 : a.regs.get? .x10 = some (scratch s) :=
      (advanced_read base 0 s .x10 (by decide) (by decide)).trans scratchReg
    obtain ⟨ptrRead, ptrAlign, lenRead, lenAlign⟩ := localReads localRecord
    have h1 := write1 env c0 _ a10 ptrRead ptrAlign
    let b := writeAdvanced base 1 a .x5 (stateBase mapping s)
    have c1 : Cursor s base 2 b := h1.2
    have b5 : b.regs.get? .x5 = some (stateBase mapping s) := written_read_next _ _ _ _ _ (by decide)
    have h2 := write2 env c1 _ b5 lenRead lenAlign
    let c := writeAdvanced base 2 b .x11 (mappedBytes mapping (stateBase mapping s + 184#64) 8)
    have c2 : Cursor s base 3 c := h2.2
    have c5 : c.regs.get? .x5 = some (stateBase mapping s) :=
      (written_read_other base 2 b .x11 .x5 _ (by decide) (by decide) (by decide)).trans b5
    have h3 := write3 env c2 _ c5
    have h4 := returnAt env h3.2 rfl rfl linkReg linkAligned
    refine ⟨_, ?_, h4.2, ?_, ?_⟩
    · simpa [callTrace, localRecord] using h0.1.trans (h1.1.trans (h2.1.trans (h3.1.trans h4.1)))
    · simp [branched_read, written_read_next, outcome, access, localRecord, stateBase, statePointerOffset,
        localRecordOffset]
    · simp [c, branched_read, written_read_other, written_read_next, outcome, access, localRecord,
        stateBase, statePointerOffset, localLengthOffset]
  · simp only [if_pos localRecord] at h0
    let a := branchTo base 0 s (sitePC base 5)
    have c0 : Cursor s base 5 a := h0.2
    have a11 : a.regs.get? .x11 = some (selected s) :=
      (branched_read base 0 s (sitePC base 5) .x11 (by decide) (by decide)).trans selectorReg
    have h5 := write5 env c0 _ a11
    let b := writeAdvanced base 5 a .x10 (selected s + 144#64)
    have c5 : Cursor s base 6 b := h5.2
    have b11 : b.regs.get? .x11 = some (selected s) :=
      (written_read_other base 5 a .x10 .x11 _ (by decide) (by decide) (by decide)).trans a11
    obtain ⟨lenRead, lenAlign⟩ := slotRead localRecord
    have h6 := write6 env c5 _ b11 lenRead lenAlign
    have h7 := returnAt env h6.2 rfl rfl linkReg linkAligned
    refine ⟨_, ?_, h7.2, ?_, ?_⟩
    · simpa [callTrace, localRecord] using h0.1.trans (h5.1.trans (h6.1.trans h7.1))
    · simp [b, branched_read, written_read_other, written_read_next, outcome, access, localRecord,
        slotRecordOffset]
    · simp [branched_read, written_read_next, outcome, access, localRecord, slotLengthOffset]

end Discv5.Model.ResultRecord.RISCV64
