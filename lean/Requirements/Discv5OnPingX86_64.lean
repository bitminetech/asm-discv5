import ImportedProofs.Discv5OnPing.X86_64Contract

namespace Discv5.OnPing.X86_64
open Discv5.Baseline
open Crypto.X86_64 (byteView)

/-- No status. The receive path supplies a validated ID, decoded layout and
    descriptor extents, sender endpoint, state and queue. A missing or malformed
    sequence is accepted at entry. Its EthLib scalar result gates the PONG.
    The ID, inspected RLP fields, endpoint, local sequence and Reply's public
    choices are public. Keys, randomness, other scratch and spills stay private.
    The caller owns invocation timing, isolation and use of the encrypted action.
    The loader and platform provide the linked images and execution grants. -/
def requirements : Requirements where
  image := Image.x86_64
  reference := ∀ auth l i r d code (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) initial,
    Entry auth r d c initial → ∀ e v, Execution c initial e v →
    match e.answer with
    | none => Table.status (byteView initial.mem) l d = 0#64 ∧ Reply.Stable l (byteView initial.mem) (byteView v.mem)
    | some _ => Table.status (byteView initial.mem) l d ≠ 0#64 ∧
      SendMessage.Functional l i (byteView initial.mem) (byteView v.mem) ∧
      (message r).encode.map MsgFinish.nativeBytes = .ok (MsgFinish.nativeBytes i.plaintext)
  abi := ∀ auth l i r d code (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) initial,
    Entry auth r d c initial → ∀ e v, Execution c initial e v → Returned initial v
  memorySafety := Links ∧ (∀ auth l i r d code (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) initial,
    Entry auth r d c initial → ∀ e v, Execution c initial e v →
    Protected auth r d c initial v e)
  termination := ∀ auth l i r d code (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) initial,
    Entry auth r d c initial →
    (∃ e v, Execution c initial e v) ∧
    (∀ e v, Execution c initial e v → Budget r c initial e.steps)
  concurrency := ∀ auth l i r d code (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) initial,
    Entry auth r d c initial → ∀ e v, Execution c initial e v →
    RaceFree auth r d c initial v e
  publicTrace := ∀ auth auth' l i k r d code (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code)))
    (c' : SendMessage.X86_64.Context l k (Reply.loan l (loan l code))) initial other,
    Entry auth r d c initial → Entry auth' r d c' other → Comparable d c c' initial other →
    ∀ e f v w, Execution c initial e v → Execution c' other f w → e = f
  disclosure := ∀ auth auth' l i k r d code (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code)))
    (c' : SendMessage.X86_64.Context l k (Reply.loan l (loan l code))) initial other,
    Entry auth r d c initial → Entry auth' r d c' other → Comparable d c c' initial other →
    ∀ e f v w, Execution c initial e v → Execution c' other f w →
    match e.answer with
    | none => Reply.Stable l (byteView initial.mem) (byteView v.mem) ∧ Reply.Stable l (byteView other.mem) (byteView w.mem)
    | some _ => SendMessage.Disclosure l i k (byteView v.mem) (byteView w.mem)
  timing := ∀ auth auth' l i k r d code (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code)))
    (c' : SendMessage.X86_64.Context l k (Reply.loan l (loan l code))) initial other,
    Entry auth r d c initial → Entry auth' r d c' other → Comparable d c c' initial other →
    ∀ e f v w, Execution c initial e v → Execution c' other f w →
    ∀ cost : Trace → Nat, cost e = cost f
  effects := ∀ auth l i r d code (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) initial,
    Entry auth r d c initial → ∀ e v, Execution c initial e v →
    match e.answer with
    | none => Reply.Stable l (byteView initial.mem) (byteView v.mem)
    | some a => SendMessage.Accounted l i (byteView initial.mem) (byteView v.mem) ∧
      ∃ y u w k m z, Route auth r c initial y a u w k m z ∧
        ∃ u' y', Reply.X86_64.Path c (replyCall initial.rip m) a.send u' y' z ∧
        SendMessage.X86_64.Recorded c (Reply.X86_64.sendCall (replyCall initial.rip m).rip u') (SendMessage.X86_64.labels (Reply.X86_64.sendCall (replyCall initial.rip m).rip u').rip l (Reply.X86_64.sendCall (replyCall initial.rip m).rip u') i) a.send.send

end Discv5.OnPing.X86_64
