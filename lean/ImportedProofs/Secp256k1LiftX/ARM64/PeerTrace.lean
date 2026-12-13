import ImportedProofs.Secp256k1LiftX.ARM64.WrapperView

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.Baseline (CallAccess)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Discv5.MessageDecrypt.ARM64 (ChildBorrow viewMemory_refines viewMemory_scoped)

/-- Peer operations in the admitted environment do not change the entire
    instruction, access, and stack trace of a call from a fixed entry. -/
theorem peer_independent_trace {s : State} (entry : LiftEntry s)
    (continuation : ∀ routine, (images s.pc routine).fetch (s.readReg64 .lr) = none) :
    ∃ events : List InstructionObservation,
      events.length ≤ 120000 ∧
      (∀ e ∈ events, CallAccess (wrapperScope s) (observedAccessEvent e)) ∧
      (∀ e ∈ events, e.pc ≠ s.readReg64 .lr) ∧
      ∀ (environment : BorrowEnvironment (wrapperScope s) (fun _ => True)) (tick : Nat),
        ∃ out, LinkedSchedule (images s.pc) environment tick s events out ∧
          out.pc = s.readReg64 .lr := by
  let view := wrapperView s
  let scope := wrapperScope s
  have loans : ChildBorrow scope scope := ⟨fun _ h => h, fun _ h => h⟩
  have permissions : ScopedPermissions scope view.mem := viewMemory_scoped _ _
  have memory := viewMemory_refines scope s.mem entry.wrapper_materialized
  obtain ⟨events, serial, path, cost, first, pc, _, _, _, _, _⟩ :=
    serial_first_return entry.wrapper_view continuation
  refine ⟨events, cost, path.borrowed_accesses permissions, first, ?_⟩
  intro environment tick
  obtain ⟨out, run, projection, _, _⟩ :=
    Discv5.MessageDecrypt.ARM64.LinkedExecution.schedule_refined path loans environment permissions tick s
      (wrapper_view_projection s) memory
  have samePC : serial.pc = out.pc := by
    simpa only [projection_pc] using congrArg State.pc projection
  exact ⟨out, run, samePC.symm.trans pc⟩

end Discv5.Imported.Secp256k1LiftX.ARM64
