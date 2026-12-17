import ImportedProofs.Discv5NodesSend.RISCV64Contract

namespace Discv5.NodesSend.RISCV64
open Discv5.Baseline
open Discv5.PacketEncode.RISCV64 (ramView)

/-- The caller supplies a validated request ID, a bounded slice of at most
    sixteen public ENRs, the exact encoded body length, and the Reply state
    and queue. No status is returned. The public inputs include selectors,
    start, total, endpoint and Reply's public choices. Keys, randomness,
    old scratch and spill data remain private. The caller owns the invocation
    and the encrypted action. The loader supplies mappings and execution grants. -/
def requirements : Requirements where
  image := Image.riscv64
  reference := ∀ p base l i r code (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) initial,
    Entry base r c initial → ∀ e v, Execution base c initial e v →
    SendMessage.Functional l i (ramView p initial) (ramView p v) ∧
      (message r).encode.map MsgFinish.nativeBytes = .ok (MsgFinish.nativeBytes i.plaintext)
  abi := ∀ p base l i r code (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) initial,
    Entry base r c initial → ∀ e v, Execution base c initial e v → Returned initial v
  memorySafety := Links ∧ (∀ p base l i r code (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) initial,
    Entry base r c initial → ∀ e v, Execution base c initial e v →
    Protected base r c initial v e)
  termination := ∀ p base l i r code (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) initial,
    Entry base r c initial →
    (∃ e v, Execution base c initial e v) ∧
    (∀ e v, Execution base c initial e v → Budget base r c initial e.steps)
  concurrency := ∀ p base l i r code (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) initial,
    Entry base r c initial → ∀ e v, Execution base c initial e v →
    RaceFree base r c initial v e
  publicTrace := ∀ p base l i k r code (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code)))
    (c' : SendMessage.RISCV64.Context p l k (Reply.loan l (loan l code))) initial other,
    Entry base r c initial → Entry base r c' other → Comparable c c' initial other →
    ∀ e f v w, Execution base c initial e v → Execution base c' other f w → e = f
  disclosure := ∀ p base l i k r code (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code)))
    (c' : SendMessage.RISCV64.Context p l k (Reply.loan l (loan l code))) initial other,
    Entry base r c initial → Entry base r c' other → Comparable c c' initial other →
    ∀ e f v w, Execution base c initial e v → Execution base c' other f w →
    SendMessage.Disclosure l i k (ramView p v) (ramView p w)
  timing := ∀ p base l i k r code (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code)))
    (c' : SendMessage.RISCV64.Context p l k (Reply.loan l (loan l code))) initial other,
    Entry base r c initial → Entry base r c' other → Comparable c c' initial other →
    ∀ e f v w, Execution base c initial e v → Execution base c' other f w →
    ∀ cost : Trace → Nat, cost e = cost f
  effects := ∀ p base l i r code (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) initial,
    Entry base r c initial → ∀ e v, Execution base c initial e v →
    SendMessage.Accounted l i (ramView p initial) (ramView p v) ∧
      ∃ m z, Selected p base r initial r.records.length m ∧
        Reply.RISCV64.Entry (childPC base .reply) (response r) c (replyCall m base l.scratch.base (atField l (response r).payload.length)) ∧
        Reply.RISCV64.Execution (childPC base .reply) c (replyCall m base l.scratch.base (atField l (response r).payload.length)) e.reply z ∧ v.mem = z.mem ∧
        ∃ u' y', Reply.RISCV64.Path (childPC base .reply) c (replyCall m base l.scratch.base (atField l (response r).payload.length)) e.reply u' y' z ∧
        SendMessage.RISCV64.Recorded c (Reply.RISCV64.sendCall u' (childPC base .reply) l.scratch.base) (SendMessage.RISCV64.labels c.base l (Reply.RISCV64.sendCall u' (childPC base .reply) l.scratch.base) i) e.reply.send

end Discv5.NodesSend.RISCV64
