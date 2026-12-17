import ImportedProofs.Discv5NodesPack.ARM64Disclose

namespace Discv5.NodesPack.ARM64
open Discv5.Baseline

/-- The caller supplies a bounded canonical ENR list, public selectors, ID,
    destination, total, mode, and valid Reply state and action queue. A zero
    mode counts only. Otherwise every greedy group, including the empty-list
    response, goes to NodesSend in order. The loader supplies mappings and
    execution grants. The caller owns all mutable storage and any queued
    actions. Keys, randomness and unused scratch and frame contents are
    private. SendMessage's public choices and admitted outputs apply at each
    send. Preparation, invocation timing and use of the count and encrypted
    actions are the external caller's responsibility. -/
def requirements : Requirements where
  image := arm64Image Image.arm64
  reference := ∀ l I R code (c : Driver l code R I) initial flag,
    Boundary c initial flag → ∀ es v, Execution c initial flag es v →
    Plan R (reference R) ∧ Result l code initial (reference R).length v ∧
    List.Forall₂ (fun (g : NodesSend.Request) (x : SendMessage.Input) =>
      (NodesSend.message g).encode.map MsgFinish.nativeBytes =
        .ok (MsgFinish.nativeBytes x.plaintext)) (reference R) (batch I (reference R)) ∧
    Settlement l (orders flag R I) initial.mem v.mem ∧
    (flag = 0 → Unchanged l initial.mem v.mem)
  abi := ∀ l I R code (c : Driver l code R I) initial flag,
    Boundary c initial flag → ∀ es v, Execution c initial flag es v → Returned initial v
  memorySafety := Links ∧ (∀ l I R code (c : Driver l code R I) initial flag,
    Boundary c initial flag → ∀ es v, Execution c initial flag es v →
    Protected c initial flag es v)
  termination := ∀ l I R code (c : Driver l code R I) initial flag,
    Boundary c initial flag → (∃ es v, Execution c initial flag es v) ∧
    (∀ es v, Execution c initial flag es v → Budget c initial flag (es.map Event.steps).sum)
  concurrency := ∀ l I R code (c : Driver l code R I) initial flag,
    Boundary c initial flag → ∀ es v, Execution c initial flag es v →
    RaceFree c initial flag es v
  publicTrace := ∀ l I K R code (c : Driver l code R I)
    (c' : Driver l code R K) initial other flag,
    Boundary c initial flag → Boundary c' other flag → Comparable flag c c' initial other →
    ∀ es fs v w, Execution c initial flag es v → Execution c' other flag fs w → es = fs
  disclosure := ∀ l I K R code (c : Driver l code R I)
    (c' : Driver l code R K) initial other flag,
    Boundary c initial flag → Boundary c' other flag → Comparable flag c c' initial other →
    ∀ es fs v w, Execution c initial flag es v → Execution c' other flag fs w →
    Releases l (orders flag R I) (orders flag R K)
      initial.mem other.mem v.mem w.mem
  timing := ∀ l I K R code (c : Driver l code R I)
    (c' : Driver l code R K) initial other flag,
    Boundary c initial flag → Boundary c' other flag → Comparable flag c c' initial other →
    ∀ es fs v w, Execution c initial flag es v → Execution c' other flag fs w →
    ∀ cost : List Event → Nat, cost es = cost fs
  effects := ∀ l I R code (c : Driver l code R I) initial flag,
    Boundary c initial flag → ∀ es v, Execution c initial flag es v →
    Settlement l (orders flag R I) initial.mem v.mem ∧
    Chain (ChildSafety c) (script flag R) initial es v

end Discv5.NodesPack.ARM64
