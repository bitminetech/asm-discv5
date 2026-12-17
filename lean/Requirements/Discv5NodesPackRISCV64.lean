import ImportedProofs.Discv5NodesPack.RISCV64Disclose

namespace Discv5.NodesPack.RISCV64
open Discv5.Baseline
open Discv5.PacketEncode.RISCV64 (ramView)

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
  image := Image.riscv64
  reference := ∀ p base l I R code (c : Driver p l code R I) initial flag,
    Boundary base c initial flag → ∀ es v, Execution base c initial flag es v →
    Plan R (reference R) ∧ Result p base l code initial (reference R).length v ∧
    List.Forall₂ (fun (g : NodesSend.Request) (x : SendMessage.Input) =>
      (NodesSend.message g).encode.map MsgFinish.nativeBytes =
        .ok (MsgFinish.nativeBytes x.plaintext)) (reference R) (batch I (reference R)) ∧
    Settlement l (orders flag R I) (ramView p initial) (ramView p v) ∧
    (flag = 0 → Unchanged l (ramView p initial) (ramView p v))
  abi := ∀ p base l I R code (c : Driver p l code R I) initial flag,
    Boundary base c initial flag → ∀ es v, Execution base c initial flag es v → Returned initial v
  memorySafety := Links ∧ (∀ p base l I R code (c : Driver p l code R I) initial flag,
    Boundary base c initial flag → ∀ es v, Execution base c initial flag es v →
    Protected base c initial flag es v)
  termination := ∀ p base l I R code (c : Driver p l code R I) initial flag,
    Boundary base c initial flag → (∃ es v, Execution base c initial flag es v) ∧
    (∀ es v, Execution base c initial flag es v → Budget base c initial flag (es.map Event.steps).sum)
  concurrency := ∀ p base l I R code (c : Driver p l code R I) initial flag,
    Boundary base c initial flag → ∀ es v, Execution base c initial flag es v →
    RaceFree base c initial flag es v
  publicTrace := ∀ p base l I K R code (c : Driver p l code R I)
    (c' : Driver p l code R K) initial other flag,
    Boundary base c initial flag → Boundary base c' other flag → Comparable flag c c' initial other →
    ∀ es fs v w, Execution base c initial flag es v → Execution base c' other flag fs w → es = fs
  disclosure := ∀ p base l I K R code (c : Driver p l code R I)
    (c' : Driver p l code R K) initial other flag,
    Boundary base c initial flag → Boundary base c' other flag → Comparable flag c c' initial other →
    ∀ es fs v w, Execution base c initial flag es v → Execution base c' other flag fs w →
    Releases l (orders flag R I) (orders flag R K)
      (ramView p initial) (ramView p other) (ramView p v) (ramView p w)
  timing := ∀ p base l I K R code (c : Driver p l code R I)
    (c' : Driver p l code R K) initial other flag,
    Boundary base c initial flag → Boundary base c' other flag → Comparable flag c c' initial other →
    ∀ es fs v w, Execution base c initial flag es v → Execution base c' other flag fs w →
    ∀ cost : List Event → Nat, cost es = cost fs
  effects := ∀ p base l I R code (c : Driver p l code R I) initial flag,
    Boundary base c initial flag → ∀ es v, Execution base c initial flag es v →
    Settlement l (orders flag R I) (ramView p initial) (ramView p v) ∧
    Chain (ChildSafety base c) (script flag R) initial es v

end Discv5.NodesPack.RISCV64
