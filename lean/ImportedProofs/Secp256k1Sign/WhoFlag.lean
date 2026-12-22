import ImportedProofs.Secp256k1Sign.WhoUpdate

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open Crypto.Baseline (Address Region)
open PacketEncode (Bytes SameBytes)
open SendMessage (Within Changes Generator offset_within offsets_apart)
open SendMessage.Layout (atOffset seed_regions cursor_inside slot_inside session_inside cursor_sessions)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxHeartbeats 2000000
set_option maxRecDepth 34000

variable {i : Input} {j : Nat} {m n t : Memory} {pt : Vector UInt8 33}
    {k : SessionKeys} {sig : ByteArray} {x y : Address}

structure AuthFields (i : Input) (pt : Vector UInt8 33) (sig : ByteArray) (m : Memory) : Prop where
  signature : signatureField i sig m
  point : Bytes m (i.layout.header.base + 160) pt.toList

structure HeaderBase (i : Input) (pt : Vector UInt8 33) (sig : ByteArray) (m : Memory)
    : Prop extends AuthFields i pt sig m where
  flag : m.read64 (i.layout.header.base + 32) = 2

theorem flag_base (i : Input) :
    i.layout.header.base + 32 = (atOffset i.layout.scratch 1232 8).base := by
  change i.layout.scratch.base + 1200 + 32 = i.layout.scratch.base + 1232
  rw [BitVec.add_assoc]
  rfl

theorem AuthFields.keep (h : AuthFields i pt sig m)
    (a : SameBytes m n (atOffset i.layout.scratch 1296 64))
    (b : SameBytes m n (atOffset i.layout.scratch 1360 33)) : AuthFields i pt sig n := by
  have addr : i.layout.header.base + 96 = (atOffset i.layout.scratch 1296 64).base := by
    change i.layout.scratch.base + 1200 + 96 = i.layout.scratch.base + 1296
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨u,w⟩ := h
  unfold signatureField at u
  rw [addr] at u
  rw [outgoing_base] at w
  constructor
  · unfold signatureField
    rw [addr]
    exact a.initial_bytes (by rw [Vector.length_toList]; exact Nat.le_refl 64) u
  · rw [outgoing_base]
    exact b.initial_bytes (by rw [Vector.length_toList]; exact Nat.le_refl 33) w

theorem HeaderBase.keep {off len : Nat} (h : HeaderBase i pt sig m) (u : Update i m n off len)
    (flag : off + len ≤ 1232 ∨ 1240 ≤ off) (auth : off + len ≤ 1296 ∨ 1393 ≤ off) :
    HeaderBase i pt sig n := by
  have room := u.valid.room
  have a := u.outside (other := 1296) (size := 64) (by omega) (by decide) (by omega)
  have b := u.outside (other := 1360) (size := 33) (by omega) (by decide) (by omega)
  have c := u.outside (other := 1232) (size := 8) (by omega) (by decide) flag
  have val := h.flag
  rw [flag_base] at val
  refine ⟨h.toAuthFields.keep a b,?_⟩
  rw [flag_base]
  exact (c.first (Nat.le_refl 8)).trans val

theorem Offer.flag (h : Offer i j pt k sig m) (v : i.layout.Valid i.send)
    (valid : i.Valid) (run : Stored i k m n)
    (store : SendMessage.WordEffect (held i) (withCounter i n) t (i.layout.header.base + 32) 2) :
    SessionState i k t (afterKey i) ∧ HeaderBase i pt sig t := by
  have room := v.room
  have f := offset_within (off := 1232) (n := 8) v.scratch.1 (by omega) (by decide)
  have a := offset_within (off := 1296) (n := 64) v.scratch.1 (by omega) (by decide)
  have b := offset_within (off := 1360) (n := 33) v.scratch.1 (by omega) (by decide)
  obtain ⟨state,u⟩ := (h.installed v valid run).scratch (off := 1232) (len := 8)
    v (by decide) (by omega) (by decide) (n := t) (store.footprint (by
      rw [flag_base]
      exact fun b hb => caller_region_contains_offset _ f.1 b hb))
  have prev : AuthFields i pt sig m := ⟨h.signature,h.point⟩
  have keep := run.scratch v
  exact ⟨state,(prev.keep (keep.inside a) (keep.inside b)).keep
    (u.outside (by omega) (by decide) (by decide))
    (u.outside (by omega) (by decide) (by decide)),store.valueAt⟩

end Discv5.OnWhoareyou
