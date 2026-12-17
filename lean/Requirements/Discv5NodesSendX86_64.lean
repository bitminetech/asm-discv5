import ImportedProofs.Discv5NodesSend.X86_64Contract

namespace Discv5.NodesSend.X86_64
open Discv5.Baseline
open Crypto.X86_64 (byteView)

/-- The caller supplies a validated request ID, a bounded slice of at most
    sixteen public ENRs, the exact encoded body length, and the Reply state
    and queue. No status is returned. The public inputs include selectors,
    start, total, endpoint and Reply's public choices. Keys, randomness,
    old scratch and spill data remain private. The caller owns the invocation
    and the encrypted action. The loader supplies mappings and execution grants. -/
def requirements : Requirements where
  image := Image.x86_64
  reference := ∀ auth l i r code (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) initial,
    Entry auth r c initial → ∀ e v, Execution c initial e v →
    SendMessage.Functional l i (byteView initial.mem) (byteView v.mem) ∧
      (message r).encode.map MsgFinish.nativeBytes = .ok (MsgFinish.nativeBytes i.plaintext)
  abi := ∀ auth l i r code (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) initial,
    Entry auth r c initial → ∀ e v, Execution c initial e v → Returned initial v
  memorySafety := Links ∧ (∀ auth l i r code (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) initial,
    Entry auth r c initial → ∀ e v, Execution c initial e v →
    Protected auth r c initial v e)
  termination := ∀ auth l i r code (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) initial,
    Entry auth r c initial →
    (∃ e v, Execution c initial e v) ∧
    (∀ e v, Execution c initial e v → Budget r c initial e.steps)
  concurrency := ∀ auth l i r code (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) initial,
    Entry auth r c initial → ∀ e v, Execution c initial e v →
    RaceFree auth r c initial v e
  publicTrace := ∀ auth auth' l i k r code (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code)))
    (c' : SendMessage.X86_64.Context l k (Reply.loan l (loan l code))) initial other,
    Entry auth r c initial → Entry auth' r c' other → Comparable c c' initial other →
    ∀ e f v w, Execution c initial e v → Execution c' other f w → e = f
  disclosure := ∀ auth auth' l i k r code (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code)))
    (c' : SendMessage.X86_64.Context l k (Reply.loan l (loan l code))) initial other,
    Entry auth r c initial → Entry auth' r c' other → Comparable c c' initial other →
    ∀ e f v w, Execution c initial e v → Execution c' other f w →
    SendMessage.Disclosure l i k (byteView v.mem) (byteView w.mem)
  timing := ∀ auth auth' l i k r code (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code)))
    (c' : SendMessage.X86_64.Context l k (Reply.loan l (loan l code))) initial other,
    Entry auth r c initial → Entry auth' r c' other → Comparable c c' initial other →
    ∀ e f v w, Execution c initial e v → Execution c' other f w →
    ∀ cost : Trace → Nat, cost e = cost f
  effects := ∀ auth l i r code (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) initial,
    Entry auth r c initial → ∀ e v, Execution c initial e v →
    SendMessage.Accounted l i (byteView initial.mem) (byteView v.mem) ∧
      ∃ m z, Selected r initial r.records.length m ∧
        Reply.X86_64.Entry auth (response r) c (replyCall initial.rip m) ∧
        Reply.X86_64.Execution c (replyCall initial.rip m) e.reply z ∧ v.mem = z.mem ∧
        ∃ u' y', Reply.X86_64.Path c (replyCall initial.rip m) e.reply u' y' z ∧
        SendMessage.X86_64.Recorded c (Reply.X86_64.sendCall (replyCall initial.rip m).rip u') (SendMessage.X86_64.labels (Reply.X86_64.sendCall (replyCall initial.rip m).rip u').rip l (Reply.X86_64.sendCall (replyCall initial.rip m).rip u') i) e.reply.send

end Discv5.NodesSend.X86_64
