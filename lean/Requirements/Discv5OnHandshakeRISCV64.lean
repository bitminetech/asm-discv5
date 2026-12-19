import ImportedProofs.Discv5OnHandshake.RISCV64Disclosure

namespace Discv5.OnHandshake.RISCV64
open Discv5.Baseline
open RequestDispatch (Chain)
open SendMessage (Covers)
open SendMessage.RISCV64 (Fetches)

/-- The synchronous caller owns the state, packet, scratch, stack and
    action queue, provides the decoded handshake, table invariants, loaded
    code and grants, and controls preparation, invocation and publication.
    Protect all private scalars, derived keys, scratch, registers and stack.
    Visible fixes the public wire fields, reached challenge and peer data,
    key validity and authentication verdict. Only authenticated plaintext
    enters the handler policy. Comparable specifies the public call contexts
    and table tests. Keep failed outputs and unauthenticated bytes private.
    Timing costs range over architectural observations under the target
    profile. Auxiliary access reports describe the same physical returns. -/
def requirements : Requirements where
  image := Image.riscv64
  reference := ∀ p linked l code d b initial (c : Driver p linked l code d b initial) i,
    Entry c i → ∀ es v, Execution c i es v →
    Result c i v
  abi := ∀ p linked l code d b initial (c : Driver p linked l code d b initial) i,
    Entry c i → ∀ es v, Execution c i es v →
    OnPing.RISCV64.Returned initial v
  memorySafety := Links ∧ (∀ p linked l code d b initial (c : Driver p linked l code d b initial) i,
    Entry c i → ∀ es v, Execution c i es v →
    Protected c i es v)
  termination := ∀ p linked l code d b initial (c : Driver p linked l code d b initial) i,
    Entry c i → (∃ es v, Execution c i es v) ∧
    (∀ es v, Execution c i es v →
      es.length ≤ 37 ∧ (es.flatMap Event.localOps).length ≤ 132 ∧
      Budget c i (es.map (Event.steps c i)).sum)
  concurrency := ∀ p linked l code d b initial (c : Driver p linked l code d b initial) i,
    Entry c i → ∀ es v, Execution c i es v →
    Chain (Audit c i) ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).parts i) initial es v ∧
    ∀ (read write : Word → Prop),
      (∀ q, (callerCode (MessageDecrypt.RISCV64.handshakeAddress linked)).Contains q → ¬write q) →
      (∀ q, localByte l initial q → ¬read q ∧ ¬write q) →
      ∀ op ∈ es.flatMap Event.localOps, Fetches op (fun q => ¬write q) ∧
        Covers (fun q => ¬write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write
  publicTrace := ∀ p linked l code d d' b b' initial other
    (c : Driver p linked l code d b initial) (c' : Driver p linked l code d' b' other) i j,
    Entry c i → Entry c' j → Comparable c c' i j →
    ∀ es fs v w, Execution c i es v → Execution c' j fs w →
    es.length = fs.length ∧ es.flatMap Event.localOps = fs.flatMap Event.localOps ∧
    Chain (Coupled c c' i j) ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).parts i) (initial,other) (es.zip fs) (v,w)
  disclosure := ∀ p linked l code d d' b b' initial other
    (c : Driver p linked l code d b initial) (c' : Driver p linked l code d' b' other) i j,
    Entry c i → Entry c' j → Comparable c c' i j →
    ∀ es fs v w, Execution c i es v → Execution c' j fs w →
    Disclosure c c' i j es fs v w
  timing := ∀ p linked l code d d' b b' initial other
    (c : Driver p linked l code d b initial) (c' : Driver p linked l code d' b' other) i j,
    Entry c i → Entry c' j → Comparable c c' i j →
    ∀ es fs v w, Execution c i es v → Execution c' j fs w →
    ∀ cost : Costs, ∃ n, Charges cost c c' i j ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).parts i)
      (initial,other) (es.zip fs) (v,w) n n
  effects := ∀ p linked l code d b initial (c : Driver p linked l code d b initial) i,
    Entry c i → ∀ es v, Execution c i es v →
    Settlement c i es v

end Discv5.OnHandshake.RISCV64
