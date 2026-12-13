import ImportedProofs.Secp256k1PointMul.ARM64.Functional

namespace Discv5.Imported.Secp256k1PointMul.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.CallFrame (State)
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.ChaCha20.ARM64 (execute)

/-- Scalar framing over exactly the fetched linked instructions. A peer acts on the
existing machine state through the same borrow schedule. The caller FPCR is
an independent per-thread field in the extended state. -/
inductive ScalarSchedule {base : Word} {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True)) :
    Nat → State → List InstructionObservation → State → Prop where
  | nil (tick : Nat) (s : State) : ScalarSchedule (base := base) env tick s [] s
  | step {tick : Nat} {s out : State} {op : Arm64.Instr} {image : Image}
      {events : List InstructionObservation}
      (scalar : imageScalar op = true)
      (allowed : Crypto.ARM64.Linked.Operation op)
      (running : (env.advance tick s.cpu).status = .Running)
      (site : (images base image).fetch (env.advance tick s.cpu).pc = some op)
      (fetched : (images base image).fetchMem (env.advance tick s.cpu).mem (env.advance tick s.cpu).pc = some op)
      (global : GlobalTail (execute op (env.advance tick s.cpu)) = GlobalTail (env.advance tick s.cpu))
      (safe : ¬ DataRace (observedAccessEvent (instructionObservation op (env.advance tick s.cpu))) (env.event tick s.cpu))
      (tail : ScalarSchedule (base := base) env (tick + 1) ⟨execute op (env.advance tick s.cpu), s.fpcr⟩ events out) :
      ScalarSchedule (base := base) env tick s (instructionObservation op (env.advance tick s.cpu) :: events) out

theorem lift_scalar_schedule {base : Word} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)} {tick : Nat} {s out : Arm64.State}
    {events : List InstructionObservation} (run : LinkedSchedule (images base) env tick s events out)
    (fpcr : BitVec 32) :
    ScalarSchedule (base := base) env tick ⟨s, fpcr⟩ events ⟨out, fpcr⟩ := by
  induction run with
  | nil tick cpu => exact .nil tick ⟨cpu, fpcr⟩
  | step allowed running site fetched global safe _ ih =>
    exact .step (scalar_fetch site) allowed running site fetched global safe ih

theorem ScalarSchedule.projects {base : Word} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)} {tick : Nat} {s t : State}
    {events : List InstructionObservation} (run : ScalarSchedule (base := base) env tick s events t) :
    LinkedSchedule (images base) env tick s.cpu events t.cpu := by
  induction run with
  | nil tick state => exact .nil tick state.cpu
  | step _ allowed running site fetched global safe _ ih =>
    exact .step allowed running site fetched global safe ih

theorem ScalarSchedule.preservesFPCR {base : Word} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)} {tick : Nat} {s t : State}
    {events : List InstructionObservation} (run : ScalarSchedule (base := base) env tick s events t) :
    t.fpcr = s.fpcr := by
  induction run with
  | nil => rfl
  | step _ _ _ _ _ _ _ _ ih => exact ih

theorem execute_framed {base : Word} (inv : Invocation base) (env : Environment inv)
    (tick : Nat) (fpcr : BitVec 32) :
    ∃ events out, ScalarSchedule (base := base) env tick ⟨inv.cpu, fpcr⟩ events out ∧
      out.fpcr = fpcr ∧ CallResult inv out.cpu ∧ events.length = instructionCount ∧
      (∀ e ∈ events, e.pc ≠ inv.cpu.readReg64 .lr) ∧
      (∀ e ∈ events, CallAccess (scopeAt base inv.cpu) (observedAccessEvent e)) := by
  obtain ⟨events, serial, checked⟩ := execute_serial inv
  obtain ⟨out, scheduled, result, first, accesses⟩ := checked.scheduled env tick
  exact ⟨events, ⟨out, fpcr⟩, lift_scalar_schedule scheduled fpcr, rfl, result, checked.steps, first, accesses⟩

end Discv5.Imported.Secp256k1PointMul.ARM64
