import ImportedProofs.Secp256k1PointAdd.ARM64.Equal
import Models.ARM64CallFrame

namespace Discv5.Imported.Secp256k1PointAdd.ARM64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.CallFrame (State ordinaryScalar)
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.ChaCha20.ARM64 (execute)

def scalarInstruction (op : Arm64.Instr) : Bool :=
  ordinaryScalar op || match op with
  | .bl .. | .addSubCarry .. | .dataProc3 .. | .condSelect .. => true
  | _ => false

def scalarAt (image : Image) (index : Nat) : Bool :=
  (((images 0 image).readWordOff (4 * index)).bind Arm64.decode).isSome &&
  ((((images 0 image).readWordOff (4 * index)).bind Arm64.decode).map scalarInstruction).getD false

set_option maxRecDepth 32768 in
set_option maxHeartbeats 35000000 in
theorem scalarImages (image : Image) : ∀ j : Fin ((codeRegion 0 image).bytes / 4),
    scalarAt image j.val = true := by
  cases image with
  | wrapper => decide +kernel
  | child op => cases op <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem scalar_fetch {base pc : Word} {image : Image} {op : Arm64.Instr}
    (fetched : (images base image).fetch pc = some op) : scalarInstruction op = true := by
  let prog := images base image
  let off := (pc - prog.base).toNat
  unfold Arm64.Program.fetch at fetched
  split at fetched
  · contradiction
  · change (prog.readWordOff off).bind Arm64.decode = some op at fetched
    obtain ⟨word, found, _⟩ := Option.bind_eq_some_iff.mp fetched
    have room : off % 4 = 0 ∧ off + 4 ≤ prog.code.length := by
      unfold Arm64.Program.readWordOff at found
      split at found
      · contradiction
      · rename_i aligned
        split at found
        · rename_i a b c d rest shape
          have size := congrArg List.length shape
          simp only [List.length_drop, List.length_cons] at size
          exact ⟨by simpa only [not_not] using aligned, by omega⟩
        · contradiction
    have length : prog.code.length = (codeRegion 0 image).bytes := by
      rw [show prog = images base image from rfl, image_bytes]
      cases image <;> rfl
    have pos : 4 * (off / 4) = off := by omega
    have within : off / 4 < (codeRegion 0 image).bytes / 4 := by omega
    have scalar := scalarImages image ⟨off / 4, within⟩
    unfold scalarAt at scalar
    rw [show (⟨off / 4, within⟩ : Fin ((codeRegion 0 image).bytes / 4)).val = off / 4 from rfl, pos] at scalar
    have same : (images 0 image).readWordOff off = prog.readWordOff off := by
      cases image with
      | wrapper => rfl
      | child kind => cases kind <;> rfl
    rw [same, fetched] at scalar
    exact scalar

/-- Scalar framing over exactly the fetched linked instructions. A peer acts on the
existing machine state through the same borrow schedule. The caller FPCR is
an independent per-thread field in the extended state. -/
inductive ScalarSchedule {base : Word} {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True)) :
    Nat → State → List InstructionObservation → State → Prop where
  | nil (tick : Nat) (s : State) : ScalarSchedule (base := base) env tick s [] s
  | step {tick : Nat} {s out : State} {op : Arm64.Instr} {image : Image}
      {events : List InstructionObservation}
      (scalar : scalarInstruction op = true)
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

theorem framed_equal {base : Word} (inv : Invocation base) (env : Environment inv)
    (tick : Nat) (fpcr : BitVec 32) :
    ∃ events out, ScalarSchedule (base := base) env tick ⟨inv.cpu, fpcr⟩ events out ∧
      out.fpcr = fpcr ∧ CallResult inv out.cpu ∧ events.length = instructionCount ∧
      (∀ e ∈ events, e.pc ≠ inv.cpu.readReg64 .lr) ∧
      (∀ e ∈ events, CallAccess (scopeAt base inv.cpu) (observedAccessEvent e)) := by
  obtain ⟨events, serial, checked⟩ := execute_serial inv
  obtain ⟨out, scheduled, result, first, accesses⟩ := checked.scheduled env tick
  exact ⟨events, ⟨out, fpcr⟩, lift_scalar_schedule scheduled fpcr, rfl, result, checked.steps, first, accesses⟩

end Discv5.Imported.Secp256k1PointAdd.ARM64
