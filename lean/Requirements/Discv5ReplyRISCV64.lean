import ImportedProofs.Discv5Reply.RISCV64Contract

namespace Discv5.Reply.RISCV64
open Discv5.Baseline
open Discv5.PacketEncode.RISCV64 (ramView)

/-- Reply has no status. The receive context and field bytes determine
    the message. Public choices are those of SendMessage and the payload
    length. Only the accounted encrypted SEND may leave the enclosing
    step. The nonce and scratch stay with the caller. -/
def requirements : Requirements where
  image := Image.riscv64
  reference := ∀ p base l i r code (c : SendMessage.RISCV64.Context p l i (loan l code)) initial,
    Entry base r c initial → ∀ e v, Execution base c initial e v →
    SendMessage.Functional l i (ramView p initial) (ramView p v) ∧
    ∀ (msg : EthLib.Networking.Discv5.Message) (buf : ByteArray),
      EthLib.Serialization.Rlp.joinEncodings msg.fields = .ok buf →
      r.payload = MsgFinish.nativeBytes buf → r.kind.truncate 8 = msg.type.toBitVec →
      msg.encode.map MsgFinish.nativeBytes = .ok (MsgFinish.nativeBytes i.plaintext)
  abi := ∀ p base l i r code (c : SendMessage.RISCV64.Context p l i (loan l code)) initial,
    Entry base r c initial → ∀ e v, Execution base c initial e v → SendMessage.RISCV64.Returned l initial v
  memorySafety := Links ∧ (∀ p base l i r code (c : SendMessage.RISCV64.Context p l i (loan l code)) initial,
    Entry base r c initial → ∀ e v, Execution base c initial e v → Protected base c initial v e)
  termination := ∀ p base l i r code (c : SendMessage.RISCV64.Context p l i (loan l code)) initial,
    Entry base r c initial →
    (∃ e v, Execution base c initial e v) ∧
    (∃ t xs, MsgFinish.RISCV64.Completed (childPC base .finishMessage) (first p base initial l) t xs ∧
      ∀ e v, Execution base c initial e v → e.steps ≤ 35 + 9200 + SendMessage.RISCV64.instructionBound c (sendCall t base l.scratch.base))
  concurrency := ∀ p base l i r code (c : SendMessage.RISCV64.Context p l i (loan l code)) initial,
    Entry base r c initial → ∀ e v, Execution base c initial e v → RaceFree base c initial v e
  publicTrace := ∀ p base l i k r r' code (c : SendMessage.RISCV64.Context p l i (loan l code))
    (d : SendMessage.RISCV64.Context p l k (loan l code)) initial other,
    Entry base r c initial → Entry base r' d other → Comparable r r' c d initial other →
    ∀ e f v w, Execution base c initial e v → Execution base d other f w → e = f
  disclosure := ∀ p base l i k r r' code (c : SendMessage.RISCV64.Context p l i (loan l code))
    (d : SendMessage.RISCV64.Context p l k (loan l code)) initial other,
    Entry base r c initial → Entry base r' d other → Comparable r r' c d initial other →
    ∀ e f v w, Execution base c initial e v → Execution base d other f w →
    SendMessage.Disclosure l i k (ramView p v) (ramView p w)
  timing := ∀ p base l i k r r' code (c : SendMessage.RISCV64.Context p l i (loan l code))
    (d : SendMessage.RISCV64.Context p l k (loan l code)) initial other,
    Entry base r c initial → Entry base r' d other → Comparable r r' c d initial other →
    ∀ e f v w, Execution base c initial e v → Execution base d other f w →
    ∀ cost : Trace → Nat, cost e = cost f
  effects := ∀ p base l i r code (c : SendMessage.RISCV64.Context p l i (loan l code)) initial,
    Entry base r c initial → ∀ e v, Execution base c initial e v →
    SendMessage.Accounted l i (ramView p initial) (ramView p v) ∧
      ∃ t z, Path base c initial e t z v ∧
        SendMessage.RISCV64.Recorded c (sendCall t base l.scratch.base) (SendMessage.RISCV64.labels c.base l (sendCall t base l.scratch.base) i) e.send

end Discv5.Reply.RISCV64
