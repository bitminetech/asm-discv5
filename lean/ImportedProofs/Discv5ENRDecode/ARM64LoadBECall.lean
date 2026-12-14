import ImportedProofs.Discv5ENRDecode.ARM64Fetch
import Proofs.Discv5LoadBEARM64

namespace Discv5.ENRDecode.ARM64

open Arm64 Image

private theorem retireLoadBE {base : BitVec 64} {s t : State}
    {access : Discv5.LoadBE.ARM64.Access}
    (retired : Discv5.LoadBE.ARM64.ObservedStep (Discv5.LoadBE.ARM64.program base) s t access)
    (caller : BitVec 64) (target : Callee → BitVec 64) : Step (program caller target) s t := by
  cases retired with
  | @exec op live fetched inBody _ =>
    have fetch : (program caller target).fetchMem s.mem s.pc = some op := by
      simpa only [Program.fetchMem, noHooks,
        show (Discv5.LoadBE.ARM64.program base).externAt? s.pc = none from rfl] using fetched
    have evaluation : (program caller target).evalInst op s =
        (Discv5.LoadBE.ARM64.program base).evalInst op s := by
      simp only [Discv5.LoadBE.ARM64.instructions, List.mem_cons, List.not_mem_nil, or_false] at inBody
      rcases inBody with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    exact evaluation ▸ (.exec live fetch)

private theorem replayLoadBE {loadBase : BitVec 64} {s t : State}
    {trace : List Discv5.LoadBE.ARM64.Access}
    (run : Discv5.LoadBE.ARM64.Retires (Discv5.LoadBE.ARM64.program loadBase) trace s t)
    (caller : BitVec 64) (target : Callee → BitVec 64) : Steps (program caller target) s t := by
  induction run with
  | done => exact .refl _
  | next first _ ih => exact .step (retireLoadBE first caller target) ih

/-- Reuse the checked unaligned byte loads for the sequence number and the
two optional ports. The helper preserves the caller's stack and saved state. -/
theorem loadBERunsInCaller {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    {n : Nat} (atCall : s.pc = target .loadBE) (entry : Discv5.LoadBE.ARM64.CallEntry s n) :
    ∃ t, Steps (program base target) s t ∧ t.pc = s.readReg64 .lr ∧ t.status = .Running ∧
      (t.readReg64 .x0).toNat =
        Discv5.LoadBE.reference (Discv5.LoadBE.ARM64.inputBytes s.mem (s.readReg64 .x0) n) ∧
      Discv5.LoadBE.ARM64.Preserves s t := by
  obtain ⟨t, observed, _, _, returned, value, keep⟩ := Discv5.LoadBE.ARM64.callable s n entry
  have running : t.status = .Running :=
    (congrArg State.status keep.ambientEq).trans entry.running
  rw [atCall] at observed
  exact ⟨t, replayLoadBE observed base target, returned, running, value, keep⟩

end Discv5.ENRDecode.ARM64
