import ImportedProofs.Discv5ENRDecode.ARM64CallSites
import Equal.Discv5LoadBEARM64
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
    {n : Nat} (atCall : s.pc = target .loadBE) (entry : Discv5.LoadBE.ARM64.CallEntry s n)
    (layout : LoadLayout base target) (offset : Nat)
    (link : s.readReg64 .lr = base + BitVec.ofNat 64 offset)
    (bound : offset + 4 ≤ 0x4b0)
    (loaded : (program base target).CodeLoaded s.mem) :
    ∃ t, Steps (program base target) s t ∧ t.pc = s.readReg64 .lr ∧ t.status = .Running ∧
      (t.readReg64 .x0).toNat =
        Discv5.LoadBE.reference (Discv5.LoadBE.ARM64.inputBytes s.mem (s.readReg64 .x0) n) ∧
      Discv5.LoadBE.ARM64.Preserves s t := by
  have full : Discv5.LoadBE.ARM64.Entry s n := by
    refine ⟨entry, ?_, ?_⟩
    · change ¬ (⟨s.pc, 32⟩ : Discv5.Baseline.Region).Contains (s.readReg64 .lr)
      rw [atCall, link]
      exact layout.separate offset (by omega)
    · change s.mem.canExec (s.readReg64 .lr) 4 = true
      rw [link]
      exact returnExec loaded offset bound
  have checked := _root_.ARM64.discv5_load_be.equal
  obtain ⟨t, trace, done, _⟩ := checked.termination s n full
  obtain ⟨returned, _, running, keep⟩ := checked.abi s n t trace full done
  have value := (checked.reference s n t trace full done).1
  have observed := done.1
  rw [atCall] at observed
  exact ⟨t, replayLoadBE observed base target, returned, running, value, keep⟩

end Discv5.ENRDecode.ARM64
