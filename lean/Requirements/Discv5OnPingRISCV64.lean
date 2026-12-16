import ImportedProofs.Discv5OnPing.RISCV64Contract

namespace Discv5.OnPing.RISCV64
open Discv5.Baseline
open Discv5.PacketEncode.RISCV64 (ramView)

/-- No status. The receive path supplies a validated ID, decoded layout and
    descriptor extents, sender endpoint, state and queue. A missing or malformed
    sequence is accepted at entry. Its EthLib scalar result gates the PONG.
    The ID, inspected RLP fields, endpoint, local sequence and Reply's public
    choices are public. Keys, randomness, other scratch and spills stay private.
    The caller owns invocation timing, isolation and use of the encrypted action.
    The loader and platform provide the linked images and execution grants. -/
def requirements : Requirements where
  image := Image.riscv64
  reference := ∀ p base l i r d code (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) initial,
    Entry base r d c initial → ∀ e v, Execution base c initial e v →
    match e.answer with
    | none => Table.status (ramView p initial) l d = 0#64 ∧ Reply.Stable l (ramView p initial) (ramView p v)
    | some _ => Table.status (ramView p initial) l d ≠ 0#64 ∧
      SendMessage.Functional l i (ramView p initial) (ramView p v) ∧
      (message r).encode.map MsgFinish.nativeBytes = .ok (MsgFinish.nativeBytes i.plaintext)
  abi := ∀ p base l i r d code (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) initial,
    Entry base r d c initial → ∀ e v, Execution base c initial e v → Returned initial v
  memorySafety := Links ∧ (∀ p base l i r d code (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) initial,
    Entry base r d c initial → ∀ e v, Execution base c initial e v →
    Protected base r d c initial v e)
  termination := ∀ p base l i r d code (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) initial,
    Entry base r d c initial →
    (∃ e v, Execution base c initial e v) ∧
    (∀ e v, Execution base c initial e v → Budget base r c initial e.steps)
  concurrency := ∀ p base l i r d code (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) initial,
    Entry base r d c initial → ∀ e v, Execution base c initial e v →
    RaceFree base r d c initial v e
  publicTrace := ∀ p base l i k r d code (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code)))
    (c' : SendMessage.RISCV64.Context p l k (Reply.loan l (loan l code))) initial other,
    Entry base r d c initial → Entry base r d c' other → Comparable d c c' initial other →
    ∀ e f v w, Execution base c initial e v → Execution base c' other f w → e = f
  disclosure := ∀ p base l i k r d code (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code)))
    (c' : SendMessage.RISCV64.Context p l k (Reply.loan l (loan l code))) initial other,
    Entry base r d c initial → Entry base r d c' other → Comparable d c c' initial other →
    ∀ e f v w, Execution base c initial e v → Execution base c' other f w →
    match e.answer with
    | none => Reply.Stable l (ramView p initial) (ramView p v) ∧ Reply.Stable l (ramView p other) (ramView p w)
    | some _ => SendMessage.Disclosure l i k (ramView p v) (ramView p w)
  timing := ∀ p base l i k r d code (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code)))
    (c' : SendMessage.RISCV64.Context p l k (Reply.loan l (loan l code))) initial other,
    Entry base r d c initial → Entry base r d c' other → Comparable d c c' initial other →
    ∀ e f v w, Execution base c initial e v → Execution base c' other f w →
    ∀ cost : Trace → Nat, cost e = cost f
  effects := ∀ p base l i r d code (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) initial,
    Entry base r d c initial → ∀ e v, Execution base c initial e v →
    match e.answer with
    | none => Reply.Stable l (ramView p initial) (ramView p v)
    | some a => SendMessage.Accounted l i (ramView p initial) (ramView p v) ∧
      ∃ y u w k m z, Route base r c initial y a u w k m z ∧
        ∃ u' y', Reply.RISCV64.Path (childPC base .reply) c (replyCall m base (atField l (response r).payload.length) l.scratch.base) a.send u' y' z ∧
        SendMessage.RISCV64.Recorded c (Reply.RISCV64.sendCall u' (childPC base .reply) l.scratch.base) (SendMessage.RISCV64.labels c.base l (Reply.RISCV64.sendCall u' (childPC base .reply) l.scratch.base) i) a.send.send

end Discv5.OnPing.RISCV64
