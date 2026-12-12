import Proofs.Discv5ShellCloseX86_64WindowsPeer

namespace Discv5.ShellClose.X86_64.Windows

open X86 Discv5.Baseline

private theorem publicTraceEq {g otherGrants : Grants} {targets otherTargets : ImportTargets}
    {c d : Discv5.ShellClose.Windows.Context} {replies other : Replies} {s u t v : Cpu}
    {trace observed : List Observation} {effects peerEffects}
    (entry : Entry g targets c s) (peer : Entry otherGrants otherTargets d u)
    (same : SamePublic targets otherTargets c d replies other s u)
    (left : Finished s targets replies trace effects t)
    (right : Finished u otherTargets other observed peerEffects v) : trace = observed := by
  rw [(completed entry left.1 left.2).2.2.2, (completed peer right.1 right.2).2.2.2,
    same.code, same.stack, same.contextAddress, same.input, same.imports, same.closeResult,
    same.cleanupResult, same.closeHome, same.cleanupHome]

theorem prove : Equal requirements where
  reference := by
    intro g targets c replies s final trace effects owner socket resources entry authority run
    obtain ⟨result, out, modeled, returned, valid, status, _⟩ :=
      completedRefinement entry run.1 run.2 owner socket resources authority
    exact ⟨result, out, modeled, returned.output, valid, returned.status.trans status.symm, status⟩
  abi := by
    intro g targets c replies s final trace effects entry run
    have returned := (completed entry run.1 run.2).2.1
    refine ⟨?_, returned.ambient, returned.sp, returned.live⟩
    intro r member
    simp [calleeRegisters] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · exact returned.preserved 0 (by decide)
    · exact returned.preserved 1 (by decide)
    · exact returned.preserved 2 (by decide)
    · exact returned.preserved 3 (by decide)
    · exact returned.preserved 4 (by decide)
    · exact returned.preserved 5 (by decide)
  memorySafety := by
    intro g targets c replies s final trace effects entry run
    exact ⟨grants entry run.1 run.2, (completed entry run.1 run.2).2.1.writes⟩
  termination := by
    intro g targets c replies s entry
    obtain ⟨trace, effects, final, replay, stop, count, unique⟩ := boundedReturn (replies := replies) entry
    exact ⟨trace, effects, final, ⟨replay, stop⟩, count, fun _ _ _ run => unique _ _ _ run.1 run.2⟩
  concurrency := by
    constructor
    · intro g targets c replies s mid final before after leftCalls rightCalls entry first last stop a byte peer
      exact peerByteAtPrefix entry first last stop peer byte
    · intro owner socket step resources out effects result address value run peer
      exact run.peerReplace peer
  publicTrace := by
    intro g otherGrants targets otherTargets c d replies other s u t v trace observed effects peerEffects entry peer same left right
    exact publicTraceEq entry peer same left right
  disclosure := by
    intro g otherGrants targets otherTargets c d replies other s u t v trace observed effects peerEffects entry peer _ left right
    exact (completed entry left.1 left.2).2.1.status.trans (completed peer right.1 right.2).2.1.status.symm
  timing := by
    intro cost g otherGrants targets otherTargets c d replies other s u t v trace observed effects peerEffects entry peer same left right
    rw [publicTraceEq entry peer same left right]
  effects := by
    intro g targets c replies owner socket resources s final trace effects entry authority run
    obtain ⟨result, out, modeled, returned, _, _, bound⟩ :=
      completedRefinement entry run.1 run.2 owner socket resources authority
    exact ⟨trace_requests run.1, bound, ⟨result, out, modeled, fun _ => modeled.preservesPeerReference,
      fun _ => modeled.preservesPeerDescriptor⟩, returned.ambient.1, returned.ambient.2.1⟩

end Discv5.ShellClose.X86_64.Windows
