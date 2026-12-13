import ImportedProofs.Secp256k1PublicKey.ARM64.ReturnTrace
import ImportedProofs.Secp256k1PublicKey.ARM64.Scheduled

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.CallFrame (State)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions savedRegister)
open Crypto.Kzg.FrFromDigest (digestWords)

structure RejectionAuthority (base : Addr) (scope : BorrowScope) (s : State) : Prop where
  entry : EntryMemory base s.cpu
  image : (program base).CodeLoaded s.cpu.mem
  running : s.cpu.status = .Running
  permissions : ScopedPermissions scope s.cpu.mem
  output : ∀ i : Fin 33, scope.protected (s.cpu.readReg64 .x1 + BitVec.ofNat 64 i.val)
  outputAway : (spills s.cpu).Disjoint ⟨s.cpu.readReg64 .x1, 33⟩
  outputValid : (⟨s.cpu.readReg64 .x1, 33⟩ : Region).Valid
  textValid : ∀ i, (text (images base i)).Valid
  textOutside : ∀ i, ¬ (text (images base i)).Contains (s.cpu.readReg64 .lr)

structure ScheduledRejectResult (scope : BorrowScope) (initial out : State) : Prop where
  status : out.cpu.readReg64 .x0 = 4#64
  pc : out.cpu.pc = initial.cpu.readReg64 .lr
  stack : out.cpu.sp = initial.cpu.sp
  saved : ∀ i : Fin 12, out.cpu.readReg64 (savedRegister i.val) = initial.cpu.readReg64 (savedRegister i.val)
  output : compressedAt out.cpu.mem (initial.cpu.readReg64 .x1) =
    compressedAt initial.cpu.mem (initial.cpu.readReg64 .x1)
  fpcr : out.fpcr = initial.fpcr
  live : out.cpu.status = .Running
  platform : ScalarRegisters initial.cpu out.cpu
  readOnly : ∀ p, scope.protected p → ¬ scope.exclusive p → out.cpu.mem.cells p = initial.cpu.mem.cells p

set_option maxHeartbeats 10000000 in
theorem rejection_pair_scheduled {base : Addr} {s t : State} {scopeS scopeT : BorrowScope}
    (envS : BorrowEnvironment scopeS (fun _ => True))
    (envT : BorrowEnvironment scopeT (fun _ => True))
    (authS : RejectionAuthority base scopeS s) (authT : RejectionAuthority base scopeT t)
    (same : DispatchPublic s.cpu t.cpu) (links : s.cpu.readReg64 .lr = t.cpu.readReg64 .lr)
    (pc : s.cpu.pc = base)
    (invalid : ¬ validScalar (digestWords s.cpu.mem (s.cpu.readReg64 .x0)).value)
    (tickS tickT : Nat) :
    ∃ events outS outT,
      ScalarSchedule (base := base) envS tickS s events outS ∧
      ScalarSchedule (base := base) envT tickT t events outT ∧
      events.length = 37 ∧ ScheduledRejectResult scopeS s outS ∧ ScheduledRejectResult scopeT t outT ∧
      (∀ e ∈ events, e.pc ≠ s.cpu.readReg64 .lr) ∧
      (∀ e ∈ events, CallAccess scopeS (observedAccessEvent e)) ∧
      (∀ e ∈ events, CallAccess scopeT (observedAccessEvent e)) := by
  obtain ⟨events, serialS, serialT, runS, runT, count, rejectS, rejectT⟩ :=
    rejection_public same links pc (authS.entry.dispatch authS.image)
      (authT.entry.dispatch authT.image) authS.image authT.image authS.running authT.running invalid
  obtain ⟨outS, scheduleS, agreesS, firstS, accessesS⟩ :=
    schedule_return (s := s) (serial := ⟨serialS, s.fpcr⟩) (env := envS) runS authS.permissions
      authS.output authS.textValid authS.textOutside tickS
  obtain ⟨outT, scheduleT, agreesT, _, accessesT⟩ :=
    schedule_return (s := t) (serial := ⟨serialT, t.fpcr⟩) (env := envT) runT authT.permissions
      authT.output authT.textValid authT.textOutside tickT
  have outcome {scope : BorrowScope} {i o : State} {u : Arm64.State}
      (auth : RejectionAuthority base scope i) (serial : Rejected i.cpu u)
      (scheduled : ScheduledReturn scope i ⟨u, i.fpcr⟩ o) : ScheduledRejectResult scope i o := by
    refine ⟨(scheduled.registers .x0).trans serial.status, scheduled.pc.trans serial.pc,
      scheduled.stack.trans serial.stack, fun j => (scheduled.registers _).trans (serial.saved j),
      scheduled.output.trans ?_, scheduled.fpcr, scheduled.running.trans serial.live, scheduled.platform, scheduled.readOnly⟩
    rw [serial.memory]
    apply compressed_agreement
    intro j
    have spValid : (spills i.cpu).Valid :=
      Crypto.HMACSHA256.stackRegion_valid _ _ (by have := auth.entry.available; omega)
    have atOut := caller_region_contains_offset _ auth.outputValid j.val j.isLt
    exact spill_cells spValid (fun hit => auth.outputAway _ ⟨hit, atOut⟩)
  exact ⟨events, outS, outT, scheduleS, scheduleT, count, outcome authS rejectS agreesS,
    outcome authT rejectT agreesT, firstS, accessesS, accessesT⟩

end Discv5.Imported.Secp256k1PublicKey.ARM64
