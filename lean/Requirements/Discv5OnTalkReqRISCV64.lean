import ImportedProofs.Discv5OnTalkReq.RISCV64Contract

namespace Discv5.OnTalkReq.RISCV64
open Discv5.Baseline
open Discv5.PacketEncode.RISCV64 (ramView)

/-- OnTalkReq has no status. The parsed request ID is public, as for
    ReqidOut. The response is the EthLib TALKRESP with an empty body.
    Reply accounts for the encrypted SEND. Scratch and spills stay private.
    The receive path supplies the validated ID, peer and queue. The loader
    and execution environment supply the linked images and mappings. -/
def requirements : Requirements where
  image := Image.riscv64
  reference := ∀ p base l i id code (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) initial,
    Entry base id c initial → ∀ e v, Execution base c initial e v →
    SendMessage.Functional l i (ramView p initial) (ramView p v) ∧
    (message id).encode.map MsgFinish.nativeBytes = .ok (MsgFinish.nativeBytes i.plaintext)
  abi := ∀ p base l i id code (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) initial,
    Entry base id c initial → ∀ e v, Execution base c initial e v → SendMessage.RISCV64.Returned l initial v
  memorySafety := Links ∧ (∀ p base l i id code (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) initial,
    Entry base id c initial → ∀ e v, Execution base c initial e v → Protected base id c initial v e)
  termination := ∀ p base l i id code (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) initial,
    Entry base id c initial →
    (∃ e v, Execution base c initial e v) ∧
    (∃ t xs w ws, ReqidOut.RISCV64.Completed (childPC base .identifier) (first p base initial l) t xs ∧ MsgFinish.RISCV64.Completed (Reply.RISCV64.childPC (childPC base .reply) .finishMessage) (Reply.RISCV64.first p (childPC base .reply) (second p base l id t) l) w ws ∧
      ∀ e v, Execution base c initial e v → e.steps ≤ 37 + 171 + (35 + 9200 + SendMessage.RISCV64.instructionBound c (Reply.RISCV64.sendCall w (childPC base .reply) l.scratch.base)))
  concurrency := ∀ p base l i id code (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) initial,
    Entry base id c initial → ∀ e v, Execution base c initial e v → RaceFree base id c initial v e
  publicTrace := ∀ p base l i k id code (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code)))
    (d : SendMessage.RISCV64.Context p l k (Reply.loan l (loan l code))) initial other,
    Entry base id c initial → Entry base id d other → Comparable c d initial other →
    ∀ e f v w, Execution base c initial e v → Execution base d other f w → e = f
  disclosure := ∀ p base l i k id code (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code)))
    (d : SendMessage.RISCV64.Context p l k (Reply.loan l (loan l code))) initial other,
    Entry base id c initial → Entry base id d other → Comparable c d initial other →
    ∀ e f v w, Execution base c initial e v → Execution base d other f w →
    SendMessage.Disclosure l i k (ramView p v) (ramView p w)
  timing := ∀ p base l i k id code (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code)))
    (d : SendMessage.RISCV64.Context p l k (Reply.loan l (loan l code))) initial other,
    Entry base id c initial → Entry base id d other → Comparable c d initial other →
    ∀ e f v w, Execution base c initial e v → Execution base d other f w →
    ∀ cost : Trace → Nat, cost e = cost f
  effects := ∀ p base l i id code (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) initial,
    Entry base id c initial → ∀ e v, Execution base c initial e v →
    SendMessage.Accounted l i (ramView p initial) (ramView p v) ∧
      ∃ t z, Path base id c initial e t z v ∧
        ∃ u y, Reply.RISCV64.Path (childPC base .reply) c (second p base l id t) e.send u y z ∧
        SendMessage.RISCV64.Recorded c (Reply.RISCV64.sendCall u (childPC base .reply) l.scratch.base) (SendMessage.RISCV64.labels c.base l (Reply.RISCV64.sendCall u (childPC base .reply) l.scratch.base) i) e.send.send

end Discv5.OnTalkReq.RISCV64
