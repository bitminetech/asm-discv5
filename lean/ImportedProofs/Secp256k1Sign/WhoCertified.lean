import ImportedProofs.Secp256k1Sign.WhoPreserve
import ImportedProofs.Secp256k1Sign.WhoAttachment

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open Crypto.Baseline (Address Region)
open PacketEncode (Bytes SameBytes)
open SendMessage (Within Changes offset_within offsets_apart)
open SendMessage.Layout (atOffset)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
attribute [local irreducible] publicKey ephemeral DeriveKeys.reference IDSign.reference

variable {i : Input} {j : Nat} {m n t x : Memory} {pt : Vector UInt8 33}
    {k : SessionKeys} {sig : ByteArray} {rc code : Address}

def outgoingPoint (i : Input) : Region := atOffset i.layout.scratch 1360 33

def signatureField (i : Input) (sig : ByteArray) (m : Memory) :=
  Bytes m (i.layout.header.base + 96) (Vector.ofFn (n := 64) fun b => sig[b.val]!).toList

structure Certified (i : Input) (pt : Vector UInt8 33) (k : SessionKeys) (sig : ByteArray)
    (m : Memory) : Prop where
  state : Consumed i m
  keys : KeyBytes i k m
  signature : signatureField i sig m
  point : Bytes m (pointArea i).base pt.toList

theorem KeyBytes.transfer (h : KeyBytes i k m) (v : i.layout.Valid i.send)
    (same : ∀ p, (materialArea i).Contains p → n.read8 p = m.read8 p) : KeyBytes i k n := by
  have room := v.room
  have valid : Within (materialArea i) i.layout.scratch :=
    offset_within (off := 13064) (n := 32) v.scratch.1 (by omega) (by decide)
  constructor
  · intro b hb
    have hit := caller_region_contains_offset _ valid.1 b (by change b < 32; omega)
    exact (same _ hit).trans (h.write b hb)
  · intro b hb
    have hit := caller_region_contains_offset _ valid.1 (16+b) (by change 16+b < 32; omega)
    rw [read_address] at hit
    exact (same _ hit).trans (h.read b hb)

theorem below_keys {off len : Nat} (v : i.layout.Valid i.send)
    (hi : off + len ≤ 13064) (pos : 0 < len)
    (effect : Changes (held i) m n (atOffset i.layout.scratch off len).Contains) :
    ∀ p, (materialArea i).Contains p → n.read8 p = m.read8 p := by
  have room := v.room
  have valid : Within (materialArea i) i.layout.scratch :=
    offset_within (off := 13064) (n := 32) v.scratch.1 (by omega) (by decide)
  exact fun q hit => effect q (.inr (valid.2 q hit)) (fun bad =>
    offsets_apart (other := 13064) (size := 32) v.scratch.1 hi (by omega) pos (by decide) q ⟨bad,hit⟩)

theorem Signed.certified (h : Signed i pt n t code) (valid : i.layout.Valid i.send)
    (data : SignData i j pt m) (g : Consumed i m) (out : Derived i j m rc)
    (keys : DeriveKeys.reference (derivation i j) = some k)
    (ok : IDSign.reference (signing i pt) = .ok sig)
    (prior : ∀ p, held i p → n.read8 p = m.read8 p)
    (effect : Changes (held i) n t (signatureArea i).Contains) :
    Certified i pt k sig t := by
  have room := valid.room
  have changed : Changes (held i) m t (signatureArea i).Contains :=
    fun p seen off => (effect p seen off).trans (prior p seen)
  have point : Within (pointArea i) i.layout.scratch :=
    offset_within (off := 13128) (n := 33) valid.scratch.1 (by omega) (by decide)
  refine ⟨g.signed valid changed,(direction_bytes out keys).transfer valid
    (below_keys (off := 1296) (len := 64) valid (by decide) (by decide) changed),h.header ok,
    data.point.transfer ?_⟩
  intro b hb
  have hit := caller_region_contains_offset _ point.1 b
    (by change b < 33; simpa only [Vector.length_toList] using hb)
  exact changed _ (.inr (point.2 _ hit)) (fun bad =>
    offsets_apart (off := 1296) (n := 64) (other := 13128) (size := 33)
      valid.scratch.1 (by decide) (by omega) (by decide) (by decide) _ ⟨bad,hit⟩)

theorem Certified.publish_point (h : Certified i pt k sig m) (v : i.layout.Valid i.send)
    (move : Move i m n (outgoingPoint i) (pointArea i).base) :
    Consumed i n ∧ KeyBytes i k n ∧ signatureField i sig n ∧
      Bytes n (i.layout.header.base + 160) pt.toList := by
  have room := v.room
  have signature : Within (signatureArea i) i.layout.scratch :=
    offset_within (off := 1296) (n := 64) v.scratch.1 (by omega) (by decide)
  have addr : i.layout.header.base + 96 = (signatureArea i).base := by
    change i.layout.scratch.base + 1200 + 96 = i.layout.scratch.base + 1296
    rw [BitVec.add_assoc]; rfl
  refine ⟨h.state.scratch v (off := 1360) (len := 33) (by decide) (by omega) (by decide) move.rest,
    h.keys.transfer v (below_keys (off := 1360) (len := 33) v (by decide) (by decide) move.rest),?_,?_⟩
  · apply Bytes.transfer h.signature
    intro b hb
    rw [addr]
    have hit := caller_region_contains_offset _ signature.1 b
      (by change b < 64; simpa only [Vector.length_toList] using hb)
    exact move.rest _ (.inr (signature.2 _ hit)) (fun bad =>
      offsets_apart (off := 1296) (n := 64) (other := 1360) (size := 33)
        v.scratch.1 (by decide) (by omega) (by decide) (by decide) _ ⟨hit,bad⟩)
  · have dst : i.layout.header.base + 160 = (outgoingPoint i).base := by
      change i.layout.scratch.base + 1200 + 160 = i.layout.scratch.base + 1360
      rw [BitVec.add_assoc]; rfl
    rw [dst]
    apply h.point.transfer
    intro b hb
    exact move.bytes b (by change b < 33; simpa only [Vector.length_toList] using hb)

end Discv5.OnWhoareyou
