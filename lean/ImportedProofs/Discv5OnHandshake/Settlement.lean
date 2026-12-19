import ImportedProofs.Discv5OnHandshake.Authentication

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

variable {a u : Memory} {keys : SessionKeys}

theorem Outcome.ok (result : Outcome l i keys code m) :
    code = 0 ↔ authenticated i keys := by
  refine ⟨fun ok => ?_,fun valid => (result.accepted valid).1⟩
  by_contra bad
  have contradiction := ok.symm.trans (result.failure bad)
  contradiction

theorem Signed.rejected (h : Signed l d i j off src m) (dec : Decoded i)
    (key : DeriveKeys.reference (derivation i j) = some keys)
    (result : Outcome l i keys code n) (bad : code ≠ 0) :
    reference i = .rejected j src keys ∧ code = 7 := by
  have fail := mt result.ok.mpr bad
  exact ⟨by simp only [reference,h.found,h.origin.resolve_peer dec,verify,h.signature,key,
    afterKdf,OnHandshake.rejected dec fail],result.failure fail⟩

/-- The checked decryption status gates the first session write.
    The two copies of derived key material retain their responder direction. -/
structure Authorized (l : Layout) (d : SendMessage.Input) (i : Input) (j : Nat)
    (src : Source) (keys : SessionKeys) (m : Memory) : Prop where
  decision : reference i = .accepted j src keys (plaintext i keys)
  cache : Cache l i m
  record : EmbeddedAt l i m
  origin : Evidence l i m src
  key : KeyBytes l i keys m
  message : Outcome l i keys 0 m
  ready : Reply.Before m l d

theorem Signed.authorize (h : Signed l d i j off src m)
    (v : l.Valid d) (dec : Decoded i) (reply : l.origin = .reply)
    (key : DeriveKeys.reference (derivation i j) = some keys)
    (material : KeyBytes l i keys a) (setup : Intact l a m)
    (run : OpenKeep l m n) (result : Outcome l i keys code n)
    (ok : code = 0) (next : Intact l n t) :
    Authorized l d i j src keys t := by
  subst code
  have verdict := (accepted_iff dec).mpr
    (show Accepted i j src keys (plaintext i keys) from
      ⟨h.found,h.origin.resolve_peer dec,h.signature,key,result.ok.mp rfl,rfl⟩)
  have after := intact_before v next
  have keep := (Unchanged.after_open v run).trans after.toUnchanged
  exact ⟨verdict,keep.cache v h.data.cache,keep.embeddedAt v dec h.data.record,
    (h.origin.opened v run).workspace v (next.scratch v),material.through_open v setup run next,
    result.transfer after.clear,keep.reply v reply h.reply⟩

structure Committed (l : Layout) (d : SendMessage.Input) (i : Input) (j : Nat)
    (src : Source) (keys : SessionKeys) (m : Memory) : Prop where
  decision : reference i = .accepted j src keys (plaintext i keys)
  ptr : m.read64 (l.scratch.base+8) = l.state
  record : EmbeddedAt l i m
  origin : Evidence l i m src
  delivery : Delivery l d i keys m

theorem Authorized.commit (h : Authorized l d i j src keys m)
    (v : l.Valid d) (dec : Decoded i) (reply : l.origin = .reply)
    (install : Installed l i keys m n) : Committed l d i j src keys n := by
  have scratch := install.workspace v
  have record := scratch.inside (record_areas v 0 (by decide)).record
  have room := v.room
  exact ⟨h.decision,(scratch.word 8 (by omega)).trans h.cache.state,
    h.record.preserve v dec record.2,h.origin.workspace v scratch,
    install.delivery v reply h.ready h.message rfl⟩

theorem Committed.consume (h : Committed l d i j src keys m)
    (v : l.Valid d) (dec : Decoded i) (reply : l.origin = .reply)
    (step : ScanFrame l m n) : Committed l d i j src keys n := by
  have room := v.room
  have scratch := step.scratch v
  have record := scratch.inside (record_areas v 0 (by decide)).record
  exact ⟨h.decision,(scratch.word 8 (by omega)).trans h.ptr,
    h.record.preserve v dec record.2,h.origin.workspace v scratch,h.delivery.scan v reply step⟩

end Discv5.OnHandshake
