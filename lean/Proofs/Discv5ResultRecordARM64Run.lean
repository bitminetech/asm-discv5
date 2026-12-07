import Proofs.Discv5ResultRecordARM64Step

namespace Discv5.Model.ResultRecord.ARM64

open Arm64 Discv5.Baseline Discv5.Reference.ResultRecord

set_option maxRecDepth 6000 in
set_option linter.unusedSimpArgs false in
theorem call_run {s : State} (start : Cursor s.pc 0 s)
    (localRead : selected s = 0#64 →
      s.mem.canRead (scratch s + 8#64) 8 = true ∧ s.mem.canRead (stateBase s + 184#64) 8 = true)
    (slotRead : selected s ≠ 0#64 → s.mem.canRead (selected s + 136#64) 8 = true) :
    ∃ t, FramedReplay s.pc s (callTrace s) t ∧ t.pc = link s ∧
      (t.readReg64 (.gpr 0), t.readReg64 (.gpr 1)) = outcome s := by
  let base := s.pc
  have h0 := site0 start
  change FramedReplay base s [(sitePC base 0, none)]
      (s.setPC (sitePC base (if selected s = 0#64 then 1 else 5))) ∧
    Cursor base (if selected s = 0#64 then 1 else 5)
      (s.setPC (sitePC base (if selected s = 0#64 then 1 else 5))) at h0
  by_cases localRecord : selected s = 0#64
  · simp only [if_pos localRecord] at h0
    let a := s.setPC (sitePC base 1)
    have c0 : Cursor base 1 a := h0.2
    obtain ⟨contextRead, lengthRead⟩ := localRead localRecord
    have h1 := site1 c0 contextRead
    let b := writeAt a 9 (stateBase s) (sitePC base 2)
    have c1 : Cursor base 2 b := h1.2
    have b9 : b.readReg64 (.gpr 9) = stateBase s := write_same _ _ _ _ (by decide)
    have bm : b.mem = s.mem := write_mem _ _ _ _
    have permit : b.mem.canRead (b.readReg64 (.gpr 9) + 184#64) 8 = true := by
      rw [b9, bm]
      exact lengthRead
    have h2 := site2 c1 permit
    let c := writeAt b 1 (s.mem.read64 (stateBase s + 184#64)) (sitePC base 3)
    have h2' : FramedReplay base b [(sitePC base 2, some (stateBase s + 184#64, 8))] c ∧
        Cursor base 3 c := by
      simpa only [b9, bm] using h2
    have h3 := site3 h2'.2
    have h4 := site4 h3.2
    let d := writeAt c 0 (c.readReg64 (.gpr 9) + 192#64) (sitePC base 4)
    refine ⟨d.setPC (d.readReg64 (.gpr 30)), ?_, ?_, ?_⟩
    · simpa [callTrace, localRecord] using h0.1.trans (h1.1.trans (h2'.1.trans (h3.1.trans h4)))
    · change d.readReg64 (.gpr 30) = _
      simp [d, c, b, a, pc_read, write_read, link]
    · simp [d, c, b, a, pc_read, write_read, outcome, access, localRecord, stateBase,
        statePointerOffset, localLengthOffset, localRecordOffset]
  · simp only [if_neg localRecord] at h0
    let a := s.setPC (sitePC base 5)
    have c0 : Cursor base 5 a := h0.2
    have h5 := site5 c0
    let b := writeAt a 0 (selected s + 144#64) (sitePC base 6)
    have c5 : Cursor base 6 b := h5.2
    have b1 : b.readReg64 (.gpr 1) = selected s := write_other _ _ _ _ _ (by decide)
    have bm : b.mem = s.mem := write_mem _ _ _ _
    have permit : b.mem.canRead (b.readReg64 (.gpr 1) + 136#64) 8 = true := by
      rw [b1, bm]
      exact slotRead localRecord
    have h6 := site6 c5 permit
    let c := writeAt b 1 (s.mem.read64 (selected s + 136#64)) (sitePC base 7)
    have h6' : FramedReplay base b [(sitePC base 6, some (selected s + 136#64, 8))] c ∧
        Cursor base 7 c := by
      simpa only [b1, bm] using h6
    have h7 := site7 h6'.2
    refine ⟨c.setPC (c.readReg64 (.gpr 30)), ?_, ?_, ?_⟩
    · simpa [callTrace, localRecord] using h0.1.trans (h5.1.trans (h6'.1.trans h7))
    · change c.readReg64 (.gpr 30) = _
      simp [c, b, a, pc_read, write_read, link]
    · simp [c, b, a, pc_read, write_read, outcome, access, localRecord, slotLengthOffset, slotRecordOffset]

end Discv5.Model.ResultRecord.ARM64
