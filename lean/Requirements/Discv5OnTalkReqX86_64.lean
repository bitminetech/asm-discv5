import ImportedProofs.Discv5OnTalkReq.X86_64Contract

namespace Discv5.OnTalkReq.X86_64
open Discv5.Baseline
open Crypto.X86_64 (byteView)

/-- OnTalkReq has no status. The parsed request ID is public, as for
    ReqidOut. The response is the EthLib TALKRESP with an empty body.
    Reply accounts for the encrypted SEND. Scratch and spills stay private.
    The receive path supplies the validated ID, peer and queue. The loader
    and execution environment supply the linked images and mappings. -/
def requirements : Requirements where
  image := Image.x86_64
  reference := ∀ auth l i id code (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) initial,
    Entry auth id c initial → ∀ e v, Execution c initial e v →
    SendMessage.Functional l i (byteView initial.mem) (byteView v.mem) ∧
    (message id).encode.map MsgFinish.nativeBytes = .ok (MsgFinish.nativeBytes i.plaintext)
  abi := ∀ auth l i id code (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) initial,
    Entry auth id c initial → ∀ e v, Execution c initial e v → SendMessage.X86_64.Returned l initial v
  memorySafety := Links ∧ (∀ auth l i id code (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) initial,
    Entry auth id c initial → ∀ e v, Execution c initial e v → Protected auth id c initial v e)
  termination := ∀ auth l i id code (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) initial,
    Entry auth id c initial →
    (∃ e v, Execution c initial e v) ∧
    (∃ t xs w ws, ReqidOut.X86_64.Completed (first initial) t xs ∧ MsgFinish.X86_64.Completed (Reply.X86_64.first (second initial.rip t)) w ws ∧
      ∀ e v, Execution c initial e v → e.steps ≤ 22 + 104 + (21 + 1400 + SendMessage.X86_64.instructionBound c (Reply.X86_64.sendCall (second initial.rip t).rip w)))
  concurrency := ∀ auth l i id code (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) initial,
    Entry auth id c initial → ∀ e v, Execution c initial e v → RaceFree auth id c initial v e
  publicTrace := ∀ auth auth' l i k id code (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code)))
    (d : SendMessage.X86_64.Context l k (Reply.loan l (loan l code))) initial other,
    Entry auth id c initial → Entry auth' id d other → Comparable c d initial other →
    ∀ e f v w, Execution c initial e v → Execution d other f w → e = f
  disclosure := ∀ auth auth' l i k id code (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code)))
    (d : SendMessage.X86_64.Context l k (Reply.loan l (loan l code))) initial other,
    Entry auth id c initial → Entry auth' id d other → Comparable c d initial other →
    ∀ e f v w, Execution c initial e v → Execution d other f w →
    SendMessage.Disclosure l i k (byteView v.mem) (byteView w.mem)
  timing := ∀ auth auth' l i k id code (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code)))
    (d : SendMessage.X86_64.Context l k (Reply.loan l (loan l code))) initial other,
    Entry auth id c initial → Entry auth' id d other → Comparable c d initial other →
    ∀ e f v w, Execution c initial e v → Execution d other f w →
    ∀ cost : Trace → Nat, cost e = cost f
  effects := ∀ auth l i id code (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))) initial,
    Entry auth id c initial → ∀ e v, Execution c initial e v →
    SendMessage.Accounted l i (byteView initial.mem) (byteView v.mem) ∧
      ∃ t z, Path auth id c initial e t z v ∧
        ∃ u y, Reply.X86_64.Path c (second initial.rip t) e.send u y z ∧
        SendMessage.X86_64.Recorded c (Reply.X86_64.sendCall (second initial.rip t).rip u) (SendMessage.X86_64.labels (Reply.X86_64.sendCall (second initial.rip t).rip u).rip l (Reply.X86_64.sendCall (second initial.rip t).rip u) i) e.send.send

end Discv5.OnTalkReq.X86_64
