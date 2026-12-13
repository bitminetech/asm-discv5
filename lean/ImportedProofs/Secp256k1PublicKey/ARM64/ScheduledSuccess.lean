import ImportedProofs.Secp256k1PublicKey.ARM64.Scheduled

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.CallFrame (State)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions savedRegister)

structure SuccessAuthority (base : Addr) (scope : BorrowScope) (s : State) : Prop where
  entry : EntryMemory base s.cpu
  image : (program base).CodeLoaded s.cpu.mem
  running : s.cpu.status = .Running
  permissions : ScopedPermissions scope s.cpu.mem
  output : ∀ i : Fin 33, scope.protected (s.cpu.readReg64 .x1 + BitVec.ofNat 64 i.val)
  textValid : ∀ i, (text (images base i)).Valid
  textOutside : ∀ i, ¬ (text (images base i)).Contains (s.cpu.readReg64 .lr)

structure ScheduledSuccessResult (scope : BorrowScope) (initial out : State) : Prop where
  returned : ReturnedSuccess initial.cpu out.cpu (scalarOf initial.cpu)
  fpcr : out.fpcr = initial.fpcr
  platform : ScalarRegisters initial.cpu out.cpu
  readOnly : ∀ p, scope.protected p → ¬ scope.exclusive p → out.cpu.mem.cells p = initial.cpu.mem.cells p

set_option maxHeartbeats 10000000 in
theorem success_scheduled {base : Addr} {s : State} {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True)) (auth : SuccessAuthority base scope s)
    (pc : s.cpu.pc = base) (valid : validScalar (scalarOf s.cpu)) (stages : SuccessStages base s.cpu)
    (tick : Nat) :
    ∃ events out, ScalarSchedule (base := base) env tick s events out ∧ ScheduledSuccessResult scope s out ∧
      (∀ e ∈ events, e.pc ≠ s.cpu.readReg64 .lr) ∧ (∀ e ∈ events, CallAccess scope (observedAccessEvent e)) := by
  obtain ⟨events, serial, run, result⟩ := successful_serial s.cpu (auth.entry.dispatch auth.image)
    pc auth.running auth.image valid stages
  obtain ⟨out, schedule, agrees, first, accesses⟩ :=
    schedule_return (s := s) (serial := ⟨serial, s.fpcr⟩) (env := env) run auth.permissions
      auth.output auth.textValid auth.textOutside tick
  refine ⟨events, out, schedule, ⟨?_, agrees.fpcr, agrees.platform, agrees.readOnly⟩, first, accesses⟩
  refine ⟨(agrees.registers .x0).trans result.status, agrees.stack.trans result.stack,
    agrees.pc.trans result.pc, agrees.running.trans result.live,
    fun i => (agrees.registers (savedRegister i.val)).trans (result.saved i), ?_⟩
  rw [agrees.output]
  exact result.output

end Discv5.Imported.Secp256k1PublicKey.ARM64
