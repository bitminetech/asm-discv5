import ImportedProofs.Discv5HandleMessage.RISCV64Clock

namespace Discv5.HandleMessage.RISCV64
open Discv5.Baseline
open RequestDispatch (Chain)
open SendMessage (Word Covers)
open SendMessage.RISCV64 (Fetches)

/-- The dispatcher owns its saves, scratch, state and action buffers through
    the selected synchronous handler. The caller provides an authenticated
    message, the loaded code and grants, and the selected handler's resource
    context. The public envelope, layout, dispatch inputs and nested public
    choices determine the observation trace. Transport secrets and private
    temporary bytes may differ. The caller protects them, controls invocation
    timing and releases only the selected handler's permitted outputs.
    Costs charge architectural observations under the target timing profile. -/
def requirements : Requirements where
  image := Image.riscv64
  reference := ∀ p base l code d b initial (c : Driver p base l code d b initial) plaintext offset,
    Boundary c plaintext offset → ∀ es v, Execution c plaintext offset es v →
    Result c (messageBody plaintext) (reference plaintext.data.toList) v
  abi := ∀ p base l code d b initial (c : Driver p base l code d b initial) plaintext offset,
    Boundary c plaintext offset → ∀ es v, Execution c plaintext offset es v →
    OnPing.RISCV64.Returned initial v
  memorySafety := Links ∧ (∀ p base l code d b initial (c : Driver p base l code d b initial) plaintext offset,
    Boundary c plaintext offset → ∀ es v, Execution c plaintext offset es v →
    Protected c plaintext offset es v)
  termination := ∀ p base l code d b initial (c : Driver p base l code d b initial) plaintext offset,
    Boundary c plaintext offset →
    (∃ es v, Execution c plaintext offset es v) ∧
    (∀ es v, Execution c plaintext offset es v →
      es.length ≤ 15 ∧ (es.flatMap Event.localOps).length ≤ 110 ∧
      Budget c (parts base initial l offset (messageBody plaintext) (reference plaintext.data.toList)) (es.map Event.steps).sum)
  concurrency := ∀ p base l code d b initial (c : Driver p base l code d b initial) plaintext offset,
    Boundary c plaintext offset → ∀ es v, Execution c plaintext offset es v →
    Chain (Guard c) (parts base initial l offset (messageBody plaintext) (reference plaintext.data.toList)) initial es v ∧
    ∀ (read write : Word → Prop),
      (∀ q, (callerCode base).Contains q → ¬write q) →
      (∀ q, localByte l initial q → ¬read q ∧ ¬write q) →
      ∀ op ∈ es.flatMap Event.localOps, Fetches op (fun q => ¬write q) ∧
        Covers (fun q => ¬write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write
  publicTrace := ∀ p base l code d d' b b' initial other
    (c : Driver p base l code d b initial) (c' : Driver p base l code d' b' other) plaintext offset,
    Boundary c plaintext offset → Boundary c' plaintext offset → Comparable c c' plaintext offset →
    ∀ es fs v w, Execution c plaintext offset es v → Execution c' plaintext offset fs w →
    es.length = fs.length ∧ es.flatMap Event.localOps = fs.flatMap Event.localOps ∧
    Chain (Coupled c c') (parts base initial l offset (messageBody plaintext) (reference plaintext.data.toList))
      (initial,other) (es.zip fs) (v,w)
  disclosure := ∀ p base l code d d' b b' initial other
    (c : Driver p base l code d b initial) (c' : Driver p base l code d' b' other) plaintext offset,
    Boundary c plaintext offset → Boundary c' plaintext offset → Comparable c c' plaintext offset →
    ∀ es fs v w, Execution c plaintext offset es v → Execution c' plaintext offset fs w →
    Disclosure c c' plaintext offset es fs v w
  timing := ∀ p base l code d d' b b' initial other
    (c : Driver p base l code d b initial) (c' : Driver p base l code d' b' other) plaintext offset,
    Boundary c plaintext offset → Boundary c' plaintext offset → Comparable c c' plaintext offset →
    ∀ es fs v w, Execution c plaintext offset es v → Execution c' plaintext offset fs w →
    ∀ cost : Costs, ∃ n, Charges cost c (parts base initial l offset (messageBody plaintext) (reference plaintext.data.toList)) (es.zip fs) n n
  effects := ∀ p base l code d b initial (c : Driver p base l code d b initial) plaintext offset,
    Boundary c plaintext offset → ∀ es v, Execution c plaintext offset es v →
    Settlement c plaintext offset es v

end Discv5.HandleMessage.RISCV64
