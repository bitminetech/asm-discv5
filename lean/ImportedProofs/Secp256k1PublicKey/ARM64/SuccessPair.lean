import ImportedProofs.Secp256k1PublicKey.ARM64.ScheduledSuccess

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.CallFrame (State)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.AES128CTR.ARM64 (PublicRegisters)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem SuccessWitness.public {base : Addr} {s t : Arm64.State} {left right : List InstructionObservation}
    (a : SuccessWitness base s left) (b : SuccessWitness base t right)
    (same : DispatchPublic s t) (links : s.readReg64 .lr = t.readReg64 .lr)
    (pc : s.pc = base) (valid : validScalar (scalarOf s))
    (grantS : DispatchMemory base s) (grantT : DispatchMemory base t)
    (loadedS : (program base).CodeLoaded s.mem) (loadedT : (program base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running) : left = right := by
  have dPC : a.decision.pc = base + 0x74#64 := by
    unfold scalarOf at valid
    rw [a.checked.pc, if_pos valid]
  have validT := same.branch.mp valid
  have tPC : b.decision.pc = base + 0x74#64 := by rw [b.checked.pc, if_pos validT]
  have input : PublicRegisters [20] a.decision b.decision := by
    refine ⟨dPC.trans tPC.symm, ?_, ?_⟩
    · rw [a.checked.stack, b.checked.stack, same.regs.stack]
    · intro r member
      rw [List.mem_singleton.mp member]
      exact a.checked.output.trans ((same.regs.values 1 (by decide)).trans b.checked.output.symm)
  have dispatch := dispatch_trace_public same pc grantS grantT loadedS loadedT liveS liveT
  obtain ⟨prepare, actual⟩ := prepare_trace_public input dPC a.decisionLoaded b.decisionLoaded
    (a.siteExact ▸ a.prep.live.trans a.checked.live) (b.siteExact ▸ b.prep.live.trans b.checked.live)
  rw [← a.siteExact, ← b.siteExact] at actual
  have site : a.site.pc = base + BitVec.ofNat 64 mulCall := by
    rw [a.prep.pc, dPC]
    simp [mulCall, BitVec.add_assoc]
  have children := a.childTrace.public b.childTrace site actual
  have post : PublicRegisters [20] a.terminal b.terminal := by
    refine ⟨a.terminalFacts.pc.trans b.terminalFacts.pc.symm, ?_, ?_⟩
    · rw [a.terminalFacts.sp, b.terminalFacts.sp]
      exact actual.stack
    · intro r member
      rw [List.mem_singleton.mp member]
      change a.terminal.readReg64 .x20 = b.terminal.readReg64 .x20
      rw [a.terminalFacts.destination, b.terminalFacts.destination]
      exact actual.values 20 (by decide)
  have final := successful_exit_public post links a.terminalFacts b.terminalFacts a.finishing b.finishing
  rw [a.shape, b.shape, dispatch, prepare, children, final]

private theorem scheduled_of_success {base : Addr} {s : State} {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True)) (auth : SuccessAuthority base scope s)
    {events : List InstructionObservation} {serial : Arm64.State}
    (run : LinkedExecution (images base) s.cpu events serial)
    (result : ReturnedSuccess s.cpu serial (scalarOf s.cpu)) (tick : Nat) :
    ∃ out, ScalarSchedule (base := base) env tick s events out ∧ ScheduledSuccessResult scope s out ∧
      (∀ e ∈ events, e.pc ≠ s.cpu.readReg64 .lr) ∧ (∀ e ∈ events, CallAccess scope (observedAccessEvent e)) := by
  obtain ⟨out, schedule, agrees, first, accesses⟩ :=
    schedule_return (s := s) (serial := ⟨serial, s.fpcr⟩) (env := env) run auth.permissions
      auth.output auth.textValid auth.textOutside tick
  refine ⟨out, schedule, ⟨?_, agrees.fpcr, agrees.platform, agrees.readOnly⟩, first, accesses⟩
  refine ⟨(agrees.registers .x0).trans result.status, agrees.stack.trans result.stack,
    agrees.pc.trans result.pc, agrees.running.trans result.live,
    fun i => (agrees.registers (savedRegister i.val)).trans (result.saved i), ?_⟩
  rw [agrees.output]
  exact result.output

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem success_pair_scheduled {base : Addr} {s t : State} {scopeS scopeT : BorrowScope}
    (envS : BorrowEnvironment scopeS (fun _ => True))
    (envT : BorrowEnvironment scopeT (fun _ => True))
    (authS : SuccessAuthority base scopeS s) (authT : SuccessAuthority base scopeT t)
    (same : DispatchPublic s.cpu t.cpu) (links : s.cpu.readReg64 .lr = t.cpu.readReg64 .lr)
    (pc : s.cpu.pc = base) (valid : validScalar (scalarOf s.cpu))
    (stageS : SuccessStages base s.cpu) (stageT : SuccessStages base t.cpu)
    (tickS tickT : Nat) :
    ∃ events outS outT,
      ScalarSchedule (base := base) envS tickS s events outS ∧
      ScalarSchedule (base := base) envT tickT t events outT ∧
      events.length ≤ Secp256k1PointMul.ARM64.instructionCount + 116752 ∧
      ScheduledSuccessResult scopeS s outS ∧ ScheduledSuccessResult scopeT t outT ∧
      (∀ e ∈ events, e.pc ≠ s.cpu.readReg64 .lr) ∧
      (∀ e ∈ events, CallAccess scopeS (observedAccessEvent e)) ∧
      (∀ e ∈ events, CallAccess scopeT (observedAccessEvent e)) := by
  have rs := authS.entry.dispatch authS.image
  have rt := authT.entry.dispatch authT.image
  obtain ⟨left, serialS, runS, returnedS, ⟨a⟩, bound⟩ :=
    successful_serial_traced s.cpu rs pc authS.running authS.image valid stageS
  obtain ⟨right, serialT, runT, returnedT, ⟨b⟩, _⟩ :=
    successful_serial_traced t.cpu rt (same.regs.pc.symm.trans pc) authT.running authT.image
      (same.branch.mp valid) stageT
  have trace := a.public b same links pc valid rs rt authS.image authT.image authS.running authT.running
  rw [← trace] at runT
  obtain ⟨outS, scheduleS, doneS, first, accessS⟩ := scheduled_of_success envS authS runS returnedS tickS
  obtain ⟨outT, scheduleT, doneT, _, accessT⟩ := scheduled_of_success envT authT runT returnedT tickT
  exact ⟨left, outS, outT, scheduleS, scheduleT, bound, doneS, doneT, first, accessS, accessT⟩

end Discv5.Imported.Secp256k1PublicKey.ARM64
