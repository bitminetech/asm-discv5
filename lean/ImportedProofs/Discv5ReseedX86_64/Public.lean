import ImportedProofs.Discv5ReseedX86_64.Whole

namespace Discv5.Reseed.X86_64
open X86 Crypto.Baseline Crypto.X86_64

theorem public_prefix_trace (base : Val) {left right : Cpu} (agree : PublicInputs left right)
    (pc removed : Nat) (ops : List PrepareOp) :
    preparationTrace base left pc removed ops = preparationTrace base right pc removed ops := by
  induction ops generalizing pc removed with
  | nil => rfl
  | cons op rest ih =>
    unfold preparationTrace
    rw [ih _ _]
    cases op with
    | load reg off len => cases reg <;> simp [PrepareOp.publicOperands, agree.state, agree.entropy]
    | _ => simp [PrepareOp.publicOperands, agree.stack]

theorem public_restore_trace (base : Val) {left right : Cpu} (agree : PublicInputs left right)
    (pc up : Nat) (ops : List RestoreOp) :
    restorationTrace base left pc up ops = restorationTrace base right pc up ops := by
  induction ops generalizing pc up with
  | nil => simp [restorationTrace, locals, agree.stack]
  | cons op rest ih =>
    unfold restorationTrace
    rw [ih _ _]
    cases op <;> simp [RestoreOp.publicOperands, locals, agree.stack]

theorem public_child (base destination : Val) {left right : Cpu} (agree : PublicInputs left right)
    (leftLive : left.ms = none) (rightLive : right.ms = none) :
    SameContext (child base destination left) (child base destination right) (message left) (message right) := by
  obtain ⟨_, _, lstack, linput, loutput⟩ := child_regs base destination left leftLive
  obtain ⟨_, _, rstack, rinput, routput⟩ := child_regs base destination right rightLive
  refine ⟨?_, ?_, ?_, ?_, rfl, ?_⟩
  · simp [linput, rinput, locals, agree.stack]
  · simp [loutput, routput, stateKey, agree.state]
  · simp [lstack, rstack, childStack, locals, agree.stack]
  · rw [lstack, rstack, child_return, child_return]
  · rw [message_size, message_size]

theorem same_trace (base destination : Val) (branch : UInt32)
    {left right finishedL finishedR : Cpu} {authorityL authorityR : Authority}
    (leftEntry : Entry base destination branch left authorityL)
    (rightEntry : Entry base destination branch right authorityR)
    (agree : PublicInputs left right) {lb lc ls la rb rc rs ra : List Event}
    (leftRun : AuditedSerial base destination branch left finishedL authorityL lb lc ls la)
    (rightRun : AuditedSerial base destination branch right finishedR authorityR rb rc rs ra) :
    lb = rb ∧ lc = rc ∧ ls = rs ∧ la = ra ∧
      finishedL.rip = finishedR.rip ∧ finishedL.regs.get .rsp = finishedR.regs.get .rsp := by
  obtain ⟨_, _, _, _, runL, _, _⟩ := leftRun.serial.intermediate
  obtain ⟨_, _, _, _, runR, _, _⟩ := rightRun.serial.intermediate
  have childPublic := public_child base destination agree leftEntry.live rightEntry.live
  have callee := (Crypto.X86_64.sha256.equal.publicControlAndAddresses
    destination _ _ _ _ 88 88 authorityL authorityR _ _ ls rs childPublic runL runR).1
  refine ⟨?_, ?_, callee, ?_, ?_, ?_⟩
  · rw [leftRun.beforePublic, rightRun.beforePublic, public_prefix_trace base agree]
  · rw [leftRun.callPublic, rightRun.callPublic]
    simp [branchTrace, childStack, locals, agree.stack]
  · rw [leftRun.afterPublic, rightRun.afterPublic, public_restore_trace base agree]
  · rw [leftRun.serial.result.pc, rightRun.serial.result.pc]
    exact agree.returnWord
  · rw [leftRun.serial.result.stack, rightRun.serial.result.stack, agree.stack]

theorem same_timing (base destination : Val) (branch : UInt32)
    {left right finishedL finishedR : Cpu} {authorityL authorityR : Authority}
    (leftEntry : Entry base destination branch left authorityL)
    (rightEntry : Entry base destination branch right authorityR)
    (agree : PublicInputs left right) {lb lc ls la rb rc rs ra : List Event}
    (leftRun : AuditedSerial base destination branch left finishedL authorityL lb lc ls la)
    (rightRun : AuditedSerial base destination branch right finishedR authorityR rb rc rs ra)
    (charge : Event → Nat) :
    modeledTime charge lb lc ls la = modeledTime charge rb rc rs ra := by
  obtain ⟨b,c,d,a,_,_⟩ := same_trace base destination branch leftEntry rightEntry agree leftRun rightRun
  rw [b,c,d,a]

end Discv5.Reseed.X86_64
