import Proofs.Discv5ShellCloseARM64WindowsPeer

namespace Discv5.ShellClose.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellClose.ARM64.MacOS (Writes)

theorem prove : Equal requirements where
  reference := by
    intro targets c replies s final trace effects owner socket resources entry authority run
    obtain ⟨result, out, modeled, returned, valid, status, _⟩ :=
      completedRefinement entry run.1 run.2 owner socket resources authority
    exact ⟨result, out, modeled, returned.contextValue, valid, returned.status.trans status.symm, status⟩
  abi := by
    intro targets c replies s final trace effects entry run
    have returned := (completed entry run.1 run.2).2.1
    exact ⟨returned.abi, returned.stack, returned.live⟩
  memorySafety := by
    intro targets c replies s final trace effects entry run
    have returned := (completed entry run.1 run.2).2.1
    exact ⟨grants entry run.1 run.2, returned.writes.1, returned.writes.2.1⟩
  termination := by
    intro targets c replies s entry
    obtain ⟨trace, effects, final, replay, stop, count, unique⟩ := boundedReturn (replies := replies) entry
    exact ⟨trace, effects, final, ⟨replay, stop⟩, count, fun _ _ _ run => unique _ _ _ run.1 run.2⟩
  concurrency := by
    constructor
    · intro targets c replies s mid final before after leftCalls rightCalls entry first last stop a byte peer
      exact peerByteAtPrefix entry first last stop peer byte
    · intro owner socket step resources out effects result address value run peer
      exact run.peerReplace peer
  publicTrace := by
    intro targets otherTargets c d replies other s u t v trace observed effects peerEffects entry peer same left right
    exact (publicObservations entry peer same left.1 left.2 right.1 right.2).1
  disclosure := by
    intro targets otherTargets c d replies other s u t v trace observed effects peerEffects entry peer same left right
    exact (publicObservations entry peer same left.1 left.2 right.1 right.2).2.1
  timing := by
    intro cost targets otherTargets c d replies other s u t v trace observed effects peerEffects entry peer same left right
    exact (publicObservations entry peer same left.1 left.2 right.1 right.2).2.2 cost
  effects := by
    intro targets c replies owner socket resources s final trace effects entry authority run
    obtain ⟨result, out, modeled, returned, _, _, bound⟩ :=
      completedRefinement entry run.1 run.2 owner socket resources authority
    exact ⟨trace_requests run.1, bound, ⟨result, out, modeled, fun _ => modeled.preservesPeerReference,
      fun _ => modeled.preservesPeerDescriptor⟩, returned.abi.thread⟩

end Discv5.ShellClose.ARM64.Windows
