import ImportedProofs.Discv5OnHandshake.Evidence
import ImportedProofs.Discv5OnHandshake.Decision

namespace Discv5.OnHandshake

open Arm64 (Memory)
open Crypto.Baseline (Region)
open SendMessage (Layout Within offsets_apart offset_within disjoint_flip workPrefix)
open SendMessage.Layout (atOffset session_inside)
open PacketEncode (SameBytes)
open OnMessagePacket (Intact ScanFrame OpenKeep)
open AES128GHASH.RV64 (octets)

set_option maxHeartbeats 1200000

variable {l : Layout} {d : SendMessage.Input} {m n t : Memory} {i : Input}
  {j off : Nat} {src : Source} {code : Word}

open EthLibIdentity.Networking.Discv5 (SessionKeys)

variable {a b c u w : Memory} {keys : SessionKeys}

/-- A challenge hit and authenticated ENR provenance, before the signature
    status and the scratch word have been checked. -/
structure Selected (l : Layout) (d : SendMessage.Input) (i : Input) (j off : Nat)
    (src : Source) (m : Memory) : Prop where
  found : (probe i).selected = some j
  data : HandshakeData l i j off m
  origin : Evidence l i m src
  peers : PeerKeys l i m
  reply : Reply.Before m l d

theorem Selected.advance (h : Selected l d i j off src m)
    (v : l.Valid d) (dec : Decoded i) (reply : l.origin = .reply) (frame : ResolvedFrame l m n) :
    Selected l d i j off src n :=
  ⟨h.found,h.data.advance v dec (matching h.found).1 frame.toBeforeOpen,
    h.origin.transfer frame.record,h.peers.transfer v (frame.state.inside (node_area v)),
    frame.reply v reply h.reply⟩

theorem Selected.credentials (h : Selected l d i j off src m) (dec : Decoded i) :
    j < 32 ∧ src.Bounded ∧ VerifyData l i j src m :=
  ⟨(matching h.found).1,cached_bound (h.origin.resolve_peer dec),h.origin.verifier h.peers h.data⟩

theorem Selected.refused (h : Selected l d i j off src m) (dec : Decoded i)
    (result : VerifyResult l i j src m n code)
    (bad : code ≠ 0 ∨ n.read64 (verdict l).base ≠ 1) :
    reference i = .unverified j src := by
  simp only [reference,h.found,h.origin.resolve_peer dec]
  have failed : IDVerify.reference (identity i j src) ≠ .checked true := by
    intro ok
    exact bad.elim (fun ne => ne (result.accept.mpr ok).1) (fun ne => ne (result.accept.mpr ok).2)
  unfold verify
  split
  · contradiction
  · rfl

structure Signed (l : Layout) (d : SendMessage.Input) (i : Input) (j off : Nat)
    (src : Source) (m : Memory) : Prop extends Selected l d i j off src m where
  signature : IDVerify.reference (identity i j src) = .checked true

theorem Selected.authenticate (h : Selected l d i j off src m)
    (v : l.Valid d) (dec : Decoded i) (reply : l.origin = .reply)
    (result : VerifyResult l i j src m n code)
    (ok : code = 0) (word : n.read64 (verdict l).base = 1) :
    Signed l d i j off src n :=
  ⟨h.advance v dec reply (result.preserved v),result.accept.mp ⟨ok,word⟩⟩

theorem Signed.prepare (h : Signed l d i j off src m)
    (v : l.Valid d) (dec : Decoded i) (reply : l.origin = .reply)
    (start : Intact l m n) (first : Moved l .initiator n u)
    (middle : Intact l u t) (second : Moved l .recipient t a) (finish : Intact l a b) :
    Signed l d i j off src b ∧ (keyBuffers l j).input b = derivation i j := by
  have frame := ((((ResolvedFrame.intact v start).trans (first.preserved v)).trans
    (ResolvedFrame.intact v middle)).trans (second.preserved v)).trans (ResolvedFrame.intact v finish)
  exact ⟨⟨h.advance v dec reply frame,h.signature⟩,
    input_after_copies v (matching h.found).1 h.data.ingredients h.data.sender h.data.recipient
      start first middle second finish⟩

theorem Signed.invalid (h : Signed l d i j off src m) (dec : Decoded i)
    (result : KeyResult l i j m n code) (bad : code ≠ 0) :
    reference i = .invalidKey j src ∧ code = 2 ∧ Intact l m n := by
  have key : DeriveKeys.reference (derivation i j) = none := by
    cases x : DeriveKeys.reference (derivation i j) with
    | none => rfl
    | some k => exact (bad (result.code_ok.mpr (by rw [x]; rfl))).elim
  refine ⟨?_,result.code_bad key⟩
  simp only [reference,h.found,h.origin.resolve_peer dec,verify,h.signature,key,afterKdf]

theorem Signed.derive (h : Signed l d i j off src m)
    (v : l.Valid d) (dec : Decoded i) (reply : l.origin = .reply)
    (result : KeyResult l i j m n code) (ok : code = 0) (next : Intact l n t) :
    ∃ ks, DeriveKeys.reference (derivation i j) = some ks ∧ Signed l d i j off src t ∧
      Encrypted l i off ks t ∧ KeyBytes l i ks n := by
  obtain ⟨ks,good⟩ := Option.isSome_iff_exists.mp (result.code_ok.mp ok)
  have frame := (result.preserved v).trans (ResolvedFrame.intact v next)
  have ready := h.advance v dec reply frame
  exact ⟨ks,good,⟨ready,h.signature⟩,encrypted result good next v ready.data.cipher,
    direction_bytes result good⟩

end Discv5.OnHandshake
