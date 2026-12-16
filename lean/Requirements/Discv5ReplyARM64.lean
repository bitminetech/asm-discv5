import ImportedProofs.Discv5Reply.ARM64Contract

namespace Discv5.Reply.ARM64
open Discv5.Baseline

/-- Reply has no status. The receive context and field bytes determine
    the message. Public choices are those of SendMessage and the payload
    length. Only the accounted encrypted SEND may leave the enclosing
    step. The nonce and scratch stay with the caller. -/
def requirements : Requirements where
  image := arm64Image Image.arm64
  reference := ∀ l i r code (c : SendMessage.ARM64.Context l i (loan l code)) initial,
    Entry r c initial → ∀ e v, Execution c initial e v →
    SendMessage.Functional l i initial.mem v.mem ∧
    ∀ (msg : EthLib.Networking.Discv5.Message) (buf : ByteArray),
      EthLib.Serialization.Rlp.joinEncodings msg.fields = .ok buf →
      r.payload = MsgFinish.nativeBytes buf → r.kind.truncate 8 = msg.type.toBitVec →
      msg.encode.map MsgFinish.nativeBytes = .ok (MsgFinish.nativeBytes i.plaintext)
  abi := ∀ l i r code (c : SendMessage.ARM64.Context l i (loan l code)) initial,
    Entry r c initial → ∀ e v, Execution c initial e v → SendMessage.ARM64.Returned l initial v
  memorySafety := Links ∧ (∀ l i r code (c : SendMessage.ARM64.Context l i (loan l code)) initial,
    Entry r c initial → ∀ e v, Execution c initial e v → Protected c initial v e)
  termination := ∀ l i r code (c : SendMessage.ARM64.Context l i (loan l code)) initial,
    Entry r c initial →
    (∃ e v, Execution c initial e v) ∧
    (∃ t xs, MsgFinish.ARM64.Completed (first initial) t xs ∧
      ∀ e v, Execution c initial e v → e.steps ≤ 20 + 6500 + SendMessage.ARM64.instructionBound c (sendCall initial.pc t))
  concurrency := ∀ l i r code (c : SendMessage.ARM64.Context l i (loan l code)) initial,
    Entry r c initial → ∀ e v, Execution c initial e v → RaceFree c initial v e
  publicTrace := ∀ l i k r r' code (c : SendMessage.ARM64.Context l i (loan l code))
    (d : SendMessage.ARM64.Context l k (loan l code)) initial other,
    Entry r c initial → Entry r' d other → Comparable r r' c d initial other →
    ∀ e f v w, Execution c initial e v → Execution d other f w → e = f
  disclosure := ∀ l i k r r' code (c : SendMessage.ARM64.Context l i (loan l code))
    (d : SendMessage.ARM64.Context l k (loan l code)) initial other,
    Entry r c initial → Entry r' d other → Comparable r r' c d initial other →
    ∀ e f v w, Execution c initial e v → Execution d other f w →
    SendMessage.Disclosure l i k v.mem w.mem
  timing := ∀ l i k r r' code (c : SendMessage.ARM64.Context l i (loan l code))
    (d : SendMessage.ARM64.Context l k (loan l code)) initial other,
    Entry r c initial → Entry r' d other → Comparable r r' c d initial other →
    ∀ e f v w, Execution c initial e v → Execution d other f w →
    ∀ cost : Trace → Nat, cost e = cost f
  effects := ∀ l i r code (c : SendMessage.ARM64.Context l i (loan l code)) initial,
    Entry r c initial → ∀ e v, Execution c initial e v →
    SendMessage.Accounted l i initial.mem v.mem ∧
      ∃ t z, Path c initial e t z v ∧
        SendMessage.ARM64.Recorded c (sendCall initial.pc t) (SendMessage.ARM64.labels (sendCall initial.pc t).pc l (sendCall initial.pc t) i) e.send

end Discv5.Reply.ARM64
