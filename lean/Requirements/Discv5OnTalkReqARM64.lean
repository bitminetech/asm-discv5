import ImportedProofs.Discv5OnTalkReq.ARM64Contract

namespace Discv5.OnTalkReq.ARM64
open Discv5.Baseline

/-- OnTalkReq has no status. The parsed request ID is public, as for
    ReqidOut. The response is the EthLib TALKRESP with an empty body.
    Reply accounts for the encrypted SEND. Scratch and spills stay private.
    The receive path supplies the validated ID, peer and queue. The loader
    and execution environment supply the linked images and mappings. -/
def requirements : Requirements where
  image := arm64Image Image.arm64
  reference := ∀ l i id code (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) initial,
    Entry id c initial → ∀ e v, Execution c initial e v →
    SendMessage.Functional l i initial.mem v.mem ∧
    (message id).encode.map MsgFinish.nativeBytes = .ok (MsgFinish.nativeBytes i.plaintext)
  abi := ∀ l i id code (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) initial,
    Entry id c initial → ∀ e v, Execution c initial e v → SendMessage.ARM64.Returned l initial v
  memorySafety := Links ∧ (∀ l i id code (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) initial,
    Entry id c initial → ∀ e v, Execution c initial e v → Protected id c initial v e)
  termination := ∀ l i id code (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) initial,
    Entry id c initial →
    (∃ e v, Execution c initial e v) ∧
    (∃ t xs w ws, ReqidOut.ARM64.Completed (first initial) t xs ∧ MsgFinish.ARM64.Completed (Reply.ARM64.first (second initial.pc t)) w ws ∧
      ∀ e v, Execution c initial e v → e.steps ≤ 22 + 111 + (20 + 6500 + SendMessage.ARM64.instructionBound c (Reply.ARM64.sendCall (second initial.pc t).pc w)))
  concurrency := ∀ l i id code (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) initial,
    Entry id c initial → ∀ e v, Execution c initial e v → RaceFree id c initial v e
  publicTrace := ∀ l i k id code (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code)))
    (d : SendMessage.ARM64.Context l k (Reply.loan l (loan l code))) initial other,
    Entry id c initial → Entry id d other → Comparable c d initial other →
    ∀ e f v w, Execution c initial e v → Execution d other f w → e = f
  disclosure := ∀ l i k id code (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code)))
    (d : SendMessage.ARM64.Context l k (Reply.loan l (loan l code))) initial other,
    Entry id c initial → Entry id d other → Comparable c d initial other →
    ∀ e f v w, Execution c initial e v → Execution d other f w →
    SendMessage.Disclosure l i k v.mem w.mem
  timing := ∀ l i k id code (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code)))
    (d : SendMessage.ARM64.Context l k (Reply.loan l (loan l code))) initial other,
    Entry id c initial → Entry id d other → Comparable c d initial other →
    ∀ e f v w, Execution c initial e v → Execution d other f w →
    ∀ cost : Trace → Nat, cost e = cost f
  effects := ∀ l i id code (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) initial,
    Entry id c initial → ∀ e v, Execution c initial e v →
    SendMessage.Accounted l i initial.mem v.mem ∧
      ∃ t z, Path id c initial e t z v ∧
        ∃ u y, Reply.ARM64.Path c (second initial.pc t) e.send u y z ∧
        SendMessage.ARM64.Recorded c (Reply.ARM64.sendCall (second initial.pc t).pc u) (SendMessage.ARM64.labels (Reply.ARM64.sendCall (second initial.pc t).pc u).pc l (Reply.ARM64.sendCall (second initial.pc t).pc u) i) e.send.send

end Discv5.OnTalkReq.ARM64
