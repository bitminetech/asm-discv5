import ImportedProofs.Secp256k1PublicKey.ARM64.SuccessPair
import ImportedProofs.Secp256k1PublicKey.ARM64.ScheduledRejection

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.CallFrame (State)
open Crypto.HMACSHA256.ARM64 (savedRegister)

structure ScheduledOutcome (scope : BorrowScope) (initial out : State) (answer : Outcome) : Prop where
  reference : Matches (scalarOf initial.cpu) answer
  status : out.cpu.readReg64 .x0 = answer.status.toBitVec
  pc : out.cpu.pc = initial.cpu.readReg64 .lr
  stack : out.cpu.sp = initial.cpu.sp
  saved : ∀ i : Fin 12, out.cpu.readReg64 (savedRegister i.val) = initial.cpu.readReg64 (savedRegister i.val)
  output : compressedAt out.cpu.mem (initial.cpu.readReg64 .x1) =
    match answer with
    | .valid bytes => bytes
    | .invalid => compressedAt initial.cpu.mem (initial.cpu.readReg64 .x1)
  fpcr : out.fpcr = initial.fpcr
  live : out.cpu.status = .Running
  platform : ScalarRegisters initial.cpu out.cpu
  readOnly : ∀ p, scope.protected p → ¬ scope.exclusive p → out.cpu.mem.cells p = initial.cpu.mem.cells p

def successAuthority {base : Addr} {scope : BorrowScope} {s : State}
    (h : RejectionAuthority base scope s) : SuccessAuthority base scope s :=
  ⟨h.entry, h.image, h.running, h.permissions, h.output, h.textValid, h.textOutside⟩

private theorem validOutcome {s t : State} {scope : BorrowScope} (h : ScheduledSuccessResult scope s t) :
    ScheduledOutcome scope s t (.valid (compressedAt t.cpu.mem (s.cpu.readReg64 .x1))) :=
  ⟨h.returned.output, h.returned.status, h.returned.pc, h.returned.stack,
    h.returned.saved, rfl, h.fpcr, h.returned.live, h.platform, h.readOnly⟩

private theorem invalidOutcome {s t : State} {scope : BorrowScope} (h : ScheduledRejectResult scope s t)
    (invalid : ¬ validScalar (scalarOf s.cpu)) : ScheduledOutcome scope s t .invalid :=
  ⟨invalid, h.status, h.pc, h.stack, h.saved, h.output, h.fpcr, h.live, h.platform, h.readOnly⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem outcome_pair_scheduled {base : Addr} {s t : State} {scopeS scopeT : BorrowScope}
    (envS : BorrowEnvironment scopeS (fun _ => True))
    (envT : BorrowEnvironment scopeT (fun _ => True))
    (authS : RejectionAuthority base scopeS s) (authT : RejectionAuthority base scopeT t)
    (stagesS : validScalar (scalarOf s.cpu) → SuccessStages base s.cpu)
    (stagesT : validScalar (scalarOf t.cpu) → SuccessStages base t.cpu)
    (same : DispatchPublic s.cpu t.cpu) (links : s.cpu.readReg64 .lr = t.cpu.readReg64 .lr)
    (pc : s.cpu.pc = base) (tickS tickT : Nat) :
    ∃ events outS outT answerS answerT,
      ScalarSchedule (base := base) envS tickS s events outS ∧
      ScalarSchedule (base := base) envT tickT t events outT ∧
      events.length ≤ Secp256k1PointMul.ARM64.instructionCount + 116752 ∧
      ScheduledOutcome scopeS s outS answerS ∧ ScheduledOutcome scopeT t outT answerT ∧
      (∀ e ∈ events, e.pc ≠ s.cpu.readReg64 .lr) ∧
      (∀ e ∈ events, CallAccess scopeS (observedAccessEvent e)) ∧
      (∀ e ∈ events, CallAccess scopeT (observedAccessEvent e)) := by
  by_cases valid : validScalar (scalarOf s.cpu)
  · obtain ⟨events, u, v, ls, rs, length, sDone, tDone, first, left, right⟩ :=
      success_pair_scheduled envS envT (successAuthority authS) (successAuthority authT) same links pc valid
        (stagesS valid) (stagesT (same.branch.mp valid)) tickS tickT
    exact ⟨events, u, v, _, _, ls, rs, length, validOutcome sDone, validOutcome tDone, first, left, right⟩
  · obtain ⟨events, u, v, ls, rs, length, sDone, tDone, first, left, right⟩ :=
      rejection_pair_scheduled envS envT authS authT same links pc valid tickS tickT
    have bound : events.length ≤ Secp256k1PointMul.ARM64.instructionCount + 116752 := by
      rw [length]
      omega
    exact ⟨events, u, v, _, _, ls, rs, bound,
      invalidOutcome sDone valid, invalidOutcome tDone (fun h => valid (same.branch.mpr h)), first, left, right⟩

end Discv5.Imported.Secp256k1PublicKey.ARM64
