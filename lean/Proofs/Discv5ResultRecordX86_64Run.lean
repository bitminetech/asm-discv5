import Proofs.Discv5ResultRecordX86_64Replay

namespace Discv5.Model.ResultRecord.X86_64

open X86 Discv5.Baseline Discv5.Reference.ResultRecord

set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false in
theorem call_run {s : Cpu} (start : Cursor s.rip 0 s)
    (branchSafe : canonical (sitePC s.rip 6) = true) (returnSafe : canonical (link s) = true) :
    ∃ final, FramedReplay s.rip s (callTrace s) final ∧ final.rip = link s ∧
      final.regs.rsp = stack s + 8#64 ∧ (final.regs.rax, final.regs.rdx) = outcome s := by
  let base := s.rip
  let t0 := retire 0 s
  have e0 := site0 s start.live
  have c0 : Cursor base 1 t0 := start.forward e0.1 rfl
  have h0 := at_observation start e0.1.frame rfl
  have r0 : t0.regs = s.regs := e0.1.registers
  have flag : t0.flags.zf = decide (selected s = 0#64) := e0.2
  have b1 := branch1 c0 branchSafe
  simp only [Cc.eval, flag] at b1
  let t1 := retire 1 t0
  by_cases localRecord : selected s = 0#64
  · simp only [localRecord, decide_true, Bool.not_true, Bool.false_eq_true, if_false] at b1
    have c1 : Cursor base 2 t1 := b1.2.1
    have h1 := b1.1
    have r1 : t1.regs = t0.regs := b1.2.2
    let t2 := retire 2 t1
    have e2 := site2 t1 c1.live
    have c2 : Cursor base 3 t2 := c1.forward e2 rfl
    have h2 := at_observation c1 e2.frame (observe2 t1)
    have r2 : t2.regs = _ := e2.registers
    let t3 := retire 3 t2
    have e3 := site3 t2 c2.live
    have c3 : Cursor base 4 t3 := c2.forward e3 rfl
    have h3 := at_observation c2 e3.frame (observe3 t2)
    have r3 : t3.regs = _ := e3.registers
    let t4 := retire 4 t3
    have e4 := site4 t3 c3.live
    have c4 : Cursor base 5 t4 := c3.forward e4 rfl
    have h4 := at_observation c3 e4.frame rfl
    have r4 : t4.regs = _ := e4.registers
    have input : t1.regs.rdi = scratch s := by
      rw [r1, r0]
      rfl
    have state : t2.regs.rcx = stateBase s := by
      rw [r2]
      change t1.mem.readSize .q (t1.regs.rdi + 8#64) = _
      rw [input, (h0.trans h1).kept.memory]
      rfl
    rw [input] at h2
    rw [state] at h3
    have addr : t4.regs.rax = stateBase s + 192#64 := by
      rw [r4, r3]
      exact congrArg (fun x : Address => x + 192#64) state
    have len : t4.regs.rdx = s.mem.readSize .q (stateBase s + 184#64) := by
      rw [r4, r3]
      change t2.mem.readSize .q (t2.regs.rcx + 184#64) = _
      rw [state, (h0.trans (h1.trans h2)).kept.memory]
    have prefixRun := h0.trans (h1.trans (h2.trans (h3.trans h4)))
    have stackEq : t4.regs.rsp = stack s := by
      rw [r4, r3, r2, r1, r0]
      rfl
    have memory := prefixRun.kept.memory
    have safe : canonical (t4.mem.readSize .q t4.regs.rsp) = true := by
      rw [memory, stackEq]
      exact returnSafe
    have e5 : Effect t4 (retire 5 t4) {t4.regs with rsp := t4.regs.rsp + 8}
        (t4.mem.readSize .q t4.regs.rsp) := return_effect t4 c4.live safe
    have h5 := at_observation c4 e5.frame (expected := some (.returnWord t4.regs.rsp)) rfl
    rw [stackEq] at h5
    refine ⟨retire 5 t4, ?_, ?_, ?_, ?_⟩
    · simpa only [callTrace, if_pos localRecord] using prefixRun.trans h5
    · rw [e5.pc, memory, stackEq]
      rfl
    · rw [e5.registers]
      exact congrArg (fun x : Address => x + 8#64) stackEq
    · rw [e5.registers]
      change (t4.regs.rax, t4.regs.rdx) = _
      rw [addr, len]
      simp [outcome, access, localRecord, stateBase, statePointerOffset, localLengthOffset, localRecordOffset]
  · simp only [localRecord, decide_false, Bool.not_false, if_true] at b1
    have c1 : Cursor base 6 t1 := b1.2.1
    have h1 := b1.1
    have r1 : t1.regs = t0.regs := b1.2.2
    let t6 := retire 6 t1
    have e6 := site6 t1 c1.live
    have c6 : Cursor base 7 t6 := c1.forward e6 rfl
    have h6 := at_observation c1 e6.frame rfl
    have r6 : t6.regs = _ := e6.registers
    let t7 := retire 7 t6
    have e7 := site7 t6 c6.live
    have c7 : Cursor base 8 t7 := c6.forward e7 rfl
    have h7 := at_observation c6 e7.frame (observe7 t6)
    have r7 : t7.regs = _ := e7.registers
    have slot : t6.regs.rsi = selected s := by
      rw [r6, r1, r0]
      rfl
    rw [slot] at h7
    have addr : t7.regs.rax = selected s + 144#64 := by
      rw [r7, r6, r1, r0]
      rfl
    have len : t7.regs.rdx = s.mem.readSize .q (selected s + 136#64) := by
      rw [r7]
      change t6.mem.readSize .q (t6.regs.rsi + 136#64) = _
      rw [slot, (h0.trans (h1.trans h6)).kept.memory]
    have prefixRun := h0.trans (h1.trans (h6.trans h7))
    have stackEq : t7.regs.rsp = stack s := by
      rw [r7, r6, r1, r0]
      rfl
    have memory := prefixRun.kept.memory
    have safe : canonical (t7.mem.readSize .q t7.regs.rsp) = true := by
      rw [memory, stackEq]
      exact returnSafe
    have e8 : Effect t7 (retire 8 t7) {t7.regs with rsp := t7.regs.rsp + 8}
        (t7.mem.readSize .q t7.regs.rsp) := return_effect t7 c7.live safe
    have h8 := at_observation c7 e8.frame (expected := some (.returnWord t7.regs.rsp)) rfl
    rw [stackEq] at h8
    refine ⟨retire 8 t7, ?_, ?_, ?_, ?_⟩
    · simpa only [callTrace, if_neg localRecord] using prefixRun.trans h8
    · rw [e8.pc, memory, stackEq]
      rfl
    · rw [e8.registers]
      exact congrArg (fun x : Address => x + 8#64) stackEq
    · rw [e8.registers]
      change (t7.regs.rax, t7.regs.rdx) = _
      rw [addr, len]
      simp [outcome, access, localRecord, slotLengthOffset, slotRecordOffset]

end Discv5.Model.ResultRecord.X86_64
