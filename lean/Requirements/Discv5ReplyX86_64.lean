import ImportedProofs.Discv5Reply.X86_64Contract

namespace Discv5.Reply.X86_64
open Discv5.Baseline
open Crypto.X86_64 (byteView)

/-- Reply has no status. The receive context and field bytes determine
    the message. Public choices are those of SendMessage and the payload
    length. Only the accounted encrypted SEND may leave the enclosing
    step. The nonce and scratch stay with the caller. -/
def requirements : Requirements where
  image := Image.x86_64
  reference := ∀ auth l i r code (c : SendMessage.X86_64.Context l i (loan l code)) initial,
    Entry auth r c initial → ∀ e v, Execution c initial e v →
    SendMessage.Functional l i (byteView initial.mem) (byteView v.mem) ∧
    ∀ (msg : EthLib.Networking.Discv5.Message) (buf : ByteArray),
      EthLib.Serialization.Rlp.joinEncodings msg.fields = .ok buf →
      r.payload = MsgFinish.nativeBytes buf → r.kind.truncate 8 = msg.type.toBitVec →
      msg.encode.map MsgFinish.nativeBytes = .ok (MsgFinish.nativeBytes i.plaintext)
  abi := ∀ auth l i r code (c : SendMessage.X86_64.Context l i (loan l code)) initial,
    Entry auth r c initial → ∀ e v, Execution c initial e v → SendMessage.X86_64.Returned l initial v
  memorySafety := Links ∧ (∀ auth l i r code (c : SendMessage.X86_64.Context l i (loan l code)) initial,
    Entry auth r c initial → ∀ e v, Execution c initial e v → Protected auth c initial v e)
  termination := ∀ auth l i r code (c : SendMessage.X86_64.Context l i (loan l code)) initial,
    Entry auth r c initial →
    (∃ e v, Execution c initial e v) ∧
    (∃ t xs, MsgFinish.X86_64.Completed (first initial) t xs ∧
      ∀ e v, Execution c initial e v → e.steps ≤ 21 + 1400 + SendMessage.X86_64.instructionBound c (sendCall initial.rip t))
  concurrency := ∀ auth l i r code (c : SendMessage.X86_64.Context l i (loan l code)) initial,
    Entry auth r c initial → ∀ e v, Execution c initial e v → RaceFree c initial v e
  publicTrace := ∀ auth auth' l i k r r' code (c : SendMessage.X86_64.Context l i (loan l code))
    (d : SendMessage.X86_64.Context l k (loan l code)) initial other,
    Entry auth r c initial → Entry auth' r' d other → Comparable r r' c d initial other →
    ∀ e f v w, Execution c initial e v → Execution d other f w → e = f
  disclosure := ∀ auth auth' l i k r r' code (c : SendMessage.X86_64.Context l i (loan l code))
    (d : SendMessage.X86_64.Context l k (loan l code)) initial other,
    Entry auth r c initial → Entry auth' r' d other → Comparable r r' c d initial other →
    ∀ e f v w, Execution c initial e v → Execution d other f w →
    SendMessage.Disclosure l i k (byteView v.mem) (byteView w.mem)
  timing := ∀ auth auth' l i k r r' code (c : SendMessage.X86_64.Context l i (loan l code))
    (d : SendMessage.X86_64.Context l k (loan l code)) initial other,
    Entry auth r c initial → Entry auth' r' d other → Comparable r r' c d initial other →
    ∀ e f v w, Execution c initial e v → Execution d other f w →
    ∀ cost : Trace → Nat, cost e = cost f
  effects := ∀ auth l i r code (c : SendMessage.X86_64.Context l i (loan l code)) initial,
    Entry auth r c initial → ∀ e v, Execution c initial e v →
    SendMessage.Accounted l i (byteView initial.mem) (byteView v.mem) ∧
      ∃ t z, Path c initial e t z v ∧
        SendMessage.X86_64.Recorded c (sendCall initial.rip t) (SendMessage.X86_64.labels (sendCall initial.rip t).rip l (sendCall initial.rip t) i) e.send

end Discv5.Reply.X86_64
