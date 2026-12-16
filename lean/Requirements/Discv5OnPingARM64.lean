import ImportedProofs.Discv5OnPing.ARM64Contract

namespace Discv5.OnPing.ARM64
open Discv5.Baseline

/-- No status. The receive path supplies a validated ID, decoded layout and
    descriptor extents, sender endpoint, state and queue. A missing or malformed
    sequence is accepted at entry. Its EthLib scalar result gates the PONG.
    The ID, inspected RLP fields, endpoint, local sequence and Reply's public
    choices are public. Keys, randomness, other scratch and spills stay private.
    The caller owns invocation timing, isolation and use of the encrypted action.
    The loader and platform provide the linked images and execution grants. -/
def requirements : Requirements where
  image := arm64Image Image.arm64
  reference := ∀ l i r d code (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) initial,
    Entry r d c initial → ∀ e v, Execution c initial e v →
    match e.answer with
    | none => Table.status initial.mem l d = 0#64 ∧ Reply.Stable l initial.mem v.mem
    | some _ => Table.status initial.mem l d ≠ 0#64 ∧
      SendMessage.Functional l i initial.mem v.mem ∧
      (message r).encode.map MsgFinish.nativeBytes = .ok (MsgFinish.nativeBytes i.plaintext)
  abi := ∀ l i r d code (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) initial,
    Entry r d c initial → ∀ e v, Execution c initial e v → Returned initial v
  memorySafety := Links ∧ (∀ l i r d code (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) initial,
    Entry r d c initial → ∀ e v, Execution c initial e v →
    Protected r d c initial v e)
  termination := ∀ l i r d code (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) initial,
    Entry r d c initial →
    (∃ e v, Execution c initial e v) ∧
    (∀ e v, Execution c initial e v → Budget r c initial e.steps)
  concurrency := ∀ l i r d code (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) initial,
    Entry r d c initial → ∀ e v, Execution c initial e v →
    RaceFree r d c initial v e
  publicTrace := ∀ l i k r d code (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code)))
    (c' : SendMessage.ARM64.Context l k (Reply.loan l (loan l code))) initial other,
    Entry r d c initial → Entry r d c' other → Comparable d c c' initial other →
    ∀ e f v w, Execution c initial e v → Execution c' other f w → e = f
  disclosure := ∀ l i k r d code (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code)))
    (c' : SendMessage.ARM64.Context l k (Reply.loan l (loan l code))) initial other,
    Entry r d c initial → Entry r d c' other → Comparable d c c' initial other →
    ∀ e f v w, Execution c initial e v → Execution c' other f w →
    match e.answer with
    | none => Reply.Stable l initial.mem v.mem ∧ Reply.Stable l other.mem w.mem
    | some _ => SendMessage.Disclosure l i k v.mem w.mem
  timing := ∀ l i k r d code (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code)))
    (c' : SendMessage.ARM64.Context l k (Reply.loan l (loan l code))) initial other,
    Entry r d c initial → Entry r d c' other → Comparable d c c' initial other →
    ∀ e f v w, Execution c initial e v → Execution c' other f w →
    ∀ cost : Trace → Nat, cost e = cost f
  effects := ∀ l i r d code (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) initial,
    Entry r d c initial → ∀ e v, Execution c initial e v →
    match e.answer with
    | none => Reply.Stable l initial.mem v.mem
    | some a => SendMessage.Accounted l i initial.mem v.mem ∧
      ∃ y u w k m z, Route r c initial y a u w k m z ∧
        ∃ u' y', Reply.ARM64.Path c (replyCall initial.pc m) a.send u' y' z ∧
        SendMessage.ARM64.Recorded c (Reply.ARM64.sendCall (replyCall initial.pc m).pc u') (SendMessage.ARM64.labels (Reply.ARM64.sendCall (replyCall initial.pc m).pc u').pc l (Reply.ARM64.sendCall (replyCall initial.pc m).pc u') i) a.send.send

end Discv5.OnPing.ARM64
