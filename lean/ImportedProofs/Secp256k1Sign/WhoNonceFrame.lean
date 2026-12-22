import ImportedProofs.Secp256k1Sign.WhoSendStack
import ImportedProofs.Secp256k1Sign.WhoDelivery

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open Crypto.Baseline (Address)
open Crypto.ARM64.Imported (caller_region_contains_offset)

variable {i : Input} {j : Fin 32} {m n t : Memory} {wire : ByteArray}
    {q : Address} {code : Address → Prop}

theorem QueueResult.keep (h : QueueResult m n i.layout i.send wire)
    (v : i.layout.Valid i.send) (ready : Outbound n i.layout wire)
    (same : PacketEncode.SameBytes n t i.layout.actions) :
    QueueResult m t i.layout i.send wire := by
  unfold QueueResult at *
  cases sent : enqueue i.send wire <;> rw [sent] at h
  · exact h.trans same
  · exact ⟨published_kept v ready sent h.1 same,
      fun p hit unused away => (same.byte p hit).trans (h.2 p hit unused away)⟩

theorem nonce_frame (g : RequestDispatch.Space i.layout i.send code)
    (moved : Copied id m.read8 n.read8 (request i j.val + 112) i.layout.nonce.base 12)
    (stack : i.layout.stack.Contains q) : n.read8 q = m.read8 q := by
  have transfer := RequestDispatch.nonce_transfer g j
  apply moved.frame
  intro b hb eq
  have hit := caller_region_contains_offset _ transfer.output.1 b hb
  apply g.valid.stackState q
  refine ⟨stack,?_⟩
  change q = _ at eq
  rw [eq]
  exact transfer.output.2 _ hit

theorem saved_request (v : i.layout.Valid i.send) (stack : i.layout.stack.Contains q)
    (j : Fin 32) (off b : Nat) (inside : off + b < 152) :
    q ≠ request i j.val + BitVec.ofNat 64 off + BitVec.ofNat 64 b := by
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  intro eq
  have sub := RequestDispatch.record_inside v j.isLt
  apply v.stackState q
  refine ⟨stack,?_⟩
  rw [eq]
  exact sub.2 _ (caller_region_contains_offset _ sub.1 (off + b) inside)

end Discv5.OnWhoareyou
