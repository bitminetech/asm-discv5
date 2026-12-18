import ImportedProofs.Discv5OnMessagePacket.X86_64Settlement

namespace Discv5.OnMessagePacket.X86_64
open Discv5.Baseline
open RequestDispatch (Chain)
open SendMessage (Covers)
open SendMessage.X86_64 (Fetches)

/-- The caller owns the packet state, scratch, stack and action queue for the
    synchronous call. It supplies a decoded ordinary packet, the table and queue
    invariants and the loaded image and memory grants. It protects all private
    keys, rejected plaintext, stack and temporary data and controls invocation
    timing. Lengths, addresses, search tests and the authentication decision
    are public. Successful plaintext enters the handler policy. The only
    publications are those of the selected handler or the challenge response.
    Costs depend on architectural observations under the target profile. -/
def requirements : Requirements where
  image := Image.x86_64
  reference := ∀ auth l code d b initial (c : Driver auth l code d b initial) i,
    Entry c i → ∀ es v, Execution c i es v →
    Result c i v
  abi := ∀ auth l code d b initial (c : Driver auth l code d b initial) i,
    Entry c i → ∀ es v, Execution c i es v →
    OnPing.X86_64.Returned initial v
  memorySafety := Links ∧ (∀ auth l code d b initial (c : Driver auth l code d b initial) i,
    Entry c i → ∀ es v, Execution c i es v →
    Protected c i es v)
  termination := ∀ auth l code d b initial (c : Driver auth l code d b initial) i,
    Entry c i → (∃ es v, Execution c i es v) ∧
    (∀ es v, Execution c i es v →
      es.length ≤ 17 ∧ (es.flatMap Event.localOps).length ≤ 57 ∧
      Budget c i (es.map Event.steps).sum)
  concurrency := ∀ auth l code d b initial (c : Driver auth l code d b initial) i,
    Entry c i → ∀ es v, Execution c i es v →
    Chain (Audit c i) ((route l initial).parts i) initial es v ∧
    ∀ (read write : Word → Prop),
      (∀ q, (callerCode initial).Contains q → ¬write q) →
      (∀ q, localByte l initial q → ¬read q ∧ ¬write q) →
      ∀ op ∈ es.flatMap Event.localOps, Fetches op (fun q => ¬write q) ∧
        Covers (fun q => ¬write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write
  publicTrace := ∀ auth l code d d' b b' initial other
    (c : Driver auth l code d b initial) (c' : Driver auth l code d' b' other) i j,
    Entry c i → Entry c' j → Comparable c c' i j →
    ∀ es fs v w, Execution c i es v → Execution c' j fs w →
    es.length = fs.length ∧ es.flatMap Event.localOps = fs.flatMap Event.localOps ∧
    Chain (Coupled c c' i j) ((route l initial).parts i) (initial,other) (es.zip fs) (v,w)
  disclosure := ∀ auth l code d d' b b' initial other
    (c : Driver auth l code d b initial) (c' : Driver auth l code d' b' other) i j,
    Entry c i → Entry c' j → Comparable c c' i j →
    ∀ es fs v w, Execution c i es v → Execution c' j fs w →
    Disclosure c c' i j es fs v w
  timing := ∀ auth l code d d' b b' initial other
    (c : Driver auth l code d b initial) (c' : Driver auth l code d' b' other) i j,
    Entry c i → Entry c' j → Comparable c c' i j →
    ∀ es fs v w, Execution c i es v → Execution c' j fs w →
    ∀ cost : Costs, ∃ n, Charges cost c c' i j ((route l initial).parts i)
      (initial,other) (es.zip fs) (v,w) n n
  effects := ∀ auth l code d b initial (c : Driver auth l code d b initial) i,
    Entry c i → ∀ es v, Execution c i es v →
    Settlement c i es v

end Discv5.OnMessagePacket.X86_64
