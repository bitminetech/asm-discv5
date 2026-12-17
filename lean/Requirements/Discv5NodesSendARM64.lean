import ImportedProofs.Discv5NodesSend.ARM64Contract

namespace Discv5.NodesSend.ARM64
open Discv5.Baseline

/-- The caller supplies a validated request ID, a bounded slice of at most
    sixteen public ENRs, the exact encoded body length, and the Reply state
    and queue. No status is returned. The public inputs include selectors,
    start, total, endpoint and Reply's public choices. Keys, randomness,
    old scratch and spill data remain private. The caller owns the invocation
    and the encrypted action. The loader supplies mappings and execution grants. -/
def requirements : Requirements where
  image := arm64Image Image.arm64
  reference := ∀ l i r code (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) initial,
    Entry r c initial → ∀ e v, Execution c initial e v →
    SendMessage.Functional l i initial.mem v.mem ∧
      (message r).encode.map MsgFinish.nativeBytes = .ok (MsgFinish.nativeBytes i.plaintext)
  abi := ∀ l i r code (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) initial,
    Entry r c initial → ∀ e v, Execution c initial e v → Returned initial v
  memorySafety := Links ∧ (∀ l i r code (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) initial,
    Entry r c initial → ∀ e v, Execution c initial e v →
    Protected r c initial v e)
  termination := ∀ l i r code (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) initial,
    Entry r c initial →
    (∃ e v, Execution c initial e v) ∧
    (∀ e v, Execution c initial e v → Budget r c initial e.steps)
  concurrency := ∀ l i r code (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) initial,
    Entry r c initial → ∀ e v, Execution c initial e v →
    RaceFree r c initial v e
  publicTrace := ∀ l i k r code (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code)))
    (c' : SendMessage.ARM64.Context l k (Reply.loan l (loan l code))) initial other,
    Entry r c initial → Entry r c' other → Comparable c c' initial other →
    ∀ e f v w, Execution c initial e v → Execution c' other f w → e = f
  disclosure := ∀ l i k r code (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code)))
    (c' : SendMessage.ARM64.Context l k (Reply.loan l (loan l code))) initial other,
    Entry r c initial → Entry r c' other → Comparable c c' initial other →
    ∀ e f v w, Execution c initial e v → Execution c' other f w →
    SendMessage.Disclosure l i k v.mem w.mem
  timing := ∀ l i k r code (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code)))
    (c' : SendMessage.ARM64.Context l k (Reply.loan l (loan l code))) initial other,
    Entry r c initial → Entry r c' other → Comparable c c' initial other →
    ∀ e f v w, Execution c initial e v → Execution c' other f w →
    ∀ cost : Trace → Nat, cost e = cost f
  effects := ∀ l i r code (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) initial,
    Entry r c initial → ∀ e v, Execution c initial e v →
    SendMessage.Accounted l i initial.mem v.mem ∧
      ∃ m z, Selected r initial r.records.length m ∧
        Reply.ARM64.Entry (response r) c (replyCall initial.pc m) ∧
        Reply.ARM64.Execution c (replyCall initial.pc m) e.reply z ∧ v.mem = z.mem ∧
        ∃ u' y', Reply.ARM64.Path c (replyCall initial.pc m) e.reply u' y' z ∧
        SendMessage.ARM64.Recorded c (Reply.ARM64.sendCall (replyCall initial.pc m).pc u') (SendMessage.ARM64.labels (Reply.ARM64.sendCall (replyCall initial.pc m).pc u').pc l (Reply.ARM64.sendCall (replyCall initial.pc m).pc u') i) e.reply.send

end Discv5.NodesSend.ARM64
