import ImportedProofs.Secp256k1Sign.WhoCertified

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open Crypto.Baseline (Address Region)
open PacketEncode (Bytes SameBytes)
open SendMessage (Within Changes offset_within offsets_apart)
open SendMessage.Layout (atOffset)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxHeartbeats 1800000
set_option maxRecDepth 32000

variable {i : Input} {j : Nat} {m n t x : Memory} {pt : Vector UInt8 33}
    {k : SessionKeys} {sig : ByteArray} {physical : Address → Address}

structure Offer (i : Input) (j : Nat) (pt : Vector UInt8 33) (k : SessionKeys)
    (sig : ByteArray) (m : Memory) : Prop where
  consumed : Consumed i m
  session : Cache i j m
  keys : KeyBytes i k m
  signature : signatureField i sig m
  point : Bytes m (i.layout.header.base + 160) pt.toList

theorem outgoing_base (i : Input) : i.layout.header.base + 160 = (outgoingPoint i).base := by
  change i.layout.scratch.base + 1200 + 160 = i.layout.scratch.base + 1360
  rw [BitVec.add_assoc]
  rfl

theorem point_move (v : i.layout.Valid i.send)
    (move : Copied physical n.read8 t.read8 (outgoingPoint i).base (pointArea i).base 33)
    (unique : ∀ a, held i a → ∀ b, (outgoingPoint i).Contains b → physical a = physical b → a = b)
    (before : ∀ p, held i p → n.read8 p = m.read8 p)
    (after : ∀ p, held i p → x.read8 p = t.read8 p) :
    Move i m x (outgoingPoint i) (pointArea i).base := by
  have room := v.room
  have src : Within (pointArea i) i.layout.scratch :=
    offset_within (off := 13128) (n := 33) v.scratch.1 (by omega) (by decide)
  have dst : Within (outgoingPoint i) i.layout.scratch :=
    offset_within (off := 1360) (n := 33) v.scratch.1 (by omega) (by decide)
  have h : Move i n t (outgoingPoint i) (pointArea i).base := move.move dst.1 unique
  have last := h.exit dst after
  refine ⟨?_,fun q seen away => (last.rest q seen away).trans (before q seen)⟩
  intro b hb
  exact (last.bytes b hb).trans (before _ (.inr (src.2 _ (caller_region_contains_offset _ src.1 b hb))))

theorem Certified.offer (h : Certified i pt k sig m) (v : i.layout.Valid i.send)
    (valid : i.Valid) (w : waiting i = some j)
    (move : Move i m n (outgoingPoint i) (pointArea i).base) : Offer i j pt k sig n := by
  obtain ⟨state,keys,signature,point⟩ := h.publish_point v move
  exact ⟨state,state.kept.cache v valid w,keys,signature,point⟩

end Discv5.OnWhoareyou
