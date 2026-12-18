import ImportedProofs.Discv5HandleMessage.ARM64Clock

namespace Discv5.HandleMessage.ARM64
open Discv5.Baseline
open RequestDispatch (Chain)
open SendMessage (Word Covers)
open SendMessage.ARM64 (Fetches)

/-- The dispatcher owns its saves, scratch, state and action buffers through
    the selected synchronous handler. The caller provides an authenticated
    message, the loaded code and grants, and the selected handler's resource
    context. The public envelope, layout, dispatch inputs and nested public
    choices determine the observation trace. Transport secrets and private
    temporary bytes may differ. The caller protects them, controls invocation
    timing and releases only the selected handler's permitted outputs.
    Costs charge architectural observations under the target timing profile. -/
def requirements : Requirements where
  image := arm64Image Image.arm64
  reference := ∀ l code d b initial (c : Driver l code d b initial) plaintext offset,
    Boundary c plaintext offset → ∀ es v, Execution c plaintext offset es v →
    Result c (messageBody plaintext) (reference plaintext.data.toList) v
  abi := ∀ l code d b initial (c : Driver l code d b initial) plaintext offset,
    Boundary c plaintext offset → ∀ es v, Execution c plaintext offset es v →
    OnPing.ARM64.Returned initial v
  memorySafety := Links ∧ (∀ l code d b initial (c : Driver l code d b initial) plaintext offset,
    Boundary c plaintext offset → ∀ es v, Execution c plaintext offset es v →
    Protected c plaintext offset es v)
  termination := ∀ l code d b initial (c : Driver l code d b initial) plaintext offset,
    Boundary c plaintext offset →
    (∃ es v, Execution c plaintext offset es v) ∧
    (∀ es v, Execution c plaintext offset es v →
      es.length ≤ 15 ∧ (es.flatMap Event.localOps).length ≤ 89 ∧
      Budget c (parts initial l offset (messageBody plaintext) (reference plaintext.data.toList)) (es.map Event.steps).sum)
  concurrency := ∀ l code d b initial (c : Driver l code d b initial) plaintext offset,
    Boundary c plaintext offset → ∀ es v, Execution c plaintext offset es v →
    Chain (Guard c) (parts initial l offset (messageBody plaintext) (reference plaintext.data.toList)) initial es v ∧
    ∀ (read write : Word → Prop),
      (∀ q, (callerCode initial).Contains q → ¬write q) →
      (∀ q, localByte l initial q → ¬read q ∧ ¬write q) →
      ∀ op ∈ es.flatMap Event.localOps, Fetches op (fun q => ¬write q) ∧
        Covers (fun q => ¬write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write
  publicTrace := ∀ l code d d' b b' initial other
    (c : Driver l code d b initial) (c' : Driver l code d' b' other) plaintext offset,
    Boundary c plaintext offset → Boundary c' plaintext offset → Comparable c c' plaintext offset →
    ∀ es fs v w, Execution c plaintext offset es v → Execution c' plaintext offset fs w →
    es.length = fs.length ∧ es.flatMap Event.localOps = fs.flatMap Event.localOps ∧
    Chain (Coupled c c') (parts initial l offset (messageBody plaintext) (reference plaintext.data.toList))
      (initial,other) (es.zip fs) (v,w)
  disclosure := ∀ l code d d' b b' initial other
    (c : Driver l code d b initial) (c' : Driver l code d' b' other) plaintext offset,
    Boundary c plaintext offset → Boundary c' plaintext offset → Comparable c c' plaintext offset →
    ∀ es fs v w, Execution c plaintext offset es v → Execution c' plaintext offset fs w →
    Disclosure c c' plaintext offset es fs v w
  timing := ∀ l code d d' b b' initial other
    (c : Driver l code d b initial) (c' : Driver l code d' b' other) plaintext offset,
    Boundary c plaintext offset → Boundary c' plaintext offset → Comparable c c' plaintext offset →
    ∀ es fs v w, Execution c plaintext offset es v → Execution c' plaintext offset fs w →
    ∀ cost : Costs, ∃ n, Charges cost c (parts initial l offset (messageBody plaintext) (reference plaintext.data.toList)) (es.zip fs) n n
  effects := ∀ l code d b initial (c : Driver l code d b initial) plaintext offset,
    Boundary c plaintext offset → ∀ es v, Execution c plaintext offset es v →
    Settlement c plaintext offset es v

end Discv5.HandleMessage.ARM64
