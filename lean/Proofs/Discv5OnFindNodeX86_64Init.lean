import Proofs.Discv5OnFindNodeX86_64Calls

namespace Discv5.OnFindNode.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

variable {s t : Cpu}
variable {base stop : Address} {u : Cpu} {xs ys : List Access}

theorem Replay.segment_unique (left : Replay base stop s xs t)
    (right : Replay base stop s ys u) (size : xs.length = ys.length) : t = u ∧ xs = ys := by
  induction left generalizing ys with
  | done =>
    cases right with
    | done => exact ⟨rfl,rfl⟩
    | next => simp at size
  | next _ _ fetch _ ih =>
    cases right with
    | done => simp at size
    | next _ _ fetch' tail =>
      rw [fetch] at fetch'
      cases fetch'
      have h := ih tail (Nat.succ.inj size)
      exact ⟨h.1,congrArg (_ :: ·) h.2⟩

variable {initial s : Cpu}



end Discv5.OnFindNode.X86_64
