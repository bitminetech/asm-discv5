import ImportedProofs.Secp256k1Sign.DatagramEndpoint

namespace Discv5.OnDatagram

open Arm64 (Memory)
open Crypto.HMACSHA256 (EncodedByteList)
open Discv5.RecordBuild.Change (window)
open OnWhoareyou (Copied)

set_option maxHeartbeats 3000000
set_option maxRecDepth 36000

attribute [local irreducible] Memory.read8 Memory.read64 Memory.write64

theorem offsets_ne (p : Word) (x y : Nat) (hx : x < 65536) (hy : y < 65536)
    (ne : x ≠ y) : p + BitVec.ofNat 64 x ≠ p + BitVec.ofNat 64 y := by
  intro eq
  have same := congrArg (fun n : Word => (n-p).toNat) eq
  simp only [BitVec.add_comm p,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show x < 2^64 by omega),Nat.mod_eq_of_lt (show y < 2^64 by omega)] at same
  exact ne same

variable {b : Buffers} {i : Input} {m n : Memory}

theorem Canonical.prefix (h : Canonical b i m.read8) :
    Canonical b i (packetMemory m b).read8 := by
  intro k
  refine (packet_outside _ _ _ ?_).trans (h k)
  intro j hj
  simpa only [BitVec.ofNat_add,← BitVec.add_assoc] using
    offsets_ne b.scratch (32+k.val) (8080+j) (by omega) (by omega) (by omega)

theorem Canonical.copied {physical : Word → Word} (h : Canonical b i m.read8)
    (valid : i.Valid)
    (inj : ∀ x < 32, ∀ y < i.packet.size,
      physical (b.scratch+32+BitVec.ofNat 64 x) = physical (b.scratch+8104+BitVec.ofNat 64 y) →
      b.scratch+32+BitVec.ofNat 64 x = b.scratch+8104+BitVec.ofNat 64 y)
    (step : Copied physical m.read8 n.read8 (b.scratch+8104) (b.event+56) i.packet.size) :
    Canonical b i n.read8 := by
  intro k
  refine (step.frame _ ?_).trans (h k)
  intro j hj eq
  have size := valid.2
  apply offsets_ne b.scratch (32+k.val) (8104+j) (by omega) (by omega) (by omega)
  simpa only [BitVec.ofNat_add,← BitVec.add_assoc] using inj k.val k.isLt j hj eq

/-- The decoder writes the header in a separate interval. Only the sender
    and the portion of the inbound buffer described by the event are read. -/
structure Stored (b : Buffers) (i : Input) (m : Memory) : Prop where
  sender : Canonical b i m.read8
  packet : EncodedByteList m (b.scratch+8080) i.inbound

theorem Stored.preserved (h : Stored b i m)
    (ep : ∀ j < 32, window n.read8 (b.scratch+32) j = window m.read8 (b.scratch+32) j)
    (data : ∀ j < 24 + i.packet.size,
      window n.read8 (b.scratch+8080) j = window m.read8 (b.scratch+8080) j) :
    Stored b i n := by
  obtain ⟨size,start,count,payload⟩ := h.packet
  have pre : Prefix m (b.scratch+8080) (BitVec.ofNat 64 i.packet.size) := ⟨size,start,count⟩
  have post := pre.preserved (n := n) (fun j hj => data j (by omega))
  refine ⟨fun k => (ep _ k.isLt).trans (h.sender k),post.size,post.start,post.count,?_⟩
  intro k
  have lt : k.val < i.packet.size := k.isLt
  exact (data (24+k.val) (by omega)).trans (payload k)

theorem Stored.reset (h : Stored b i m) (valid : i.Valid) :
    Stored b i (OnDatagram.reset m b.scratch) := by
  apply h.preserved
  · intro j hj
    apply reset_outside
    intro k hk
    simpa only [BitVec.ofNat_add,← BitVec.add_assoc] using
      offsets_ne b.scratch (32+j) (5472+k) (by omega) (by omega) (by omega)
  · intro j hj
    have size := valid.2
    apply reset_outside
    intro k hk
    simpa only [BitVec.ofNat_add,← BitVec.add_assoc] using
      offsets_ne b.scratch (8080+j) (5472+k) (by omega) (by omega) (by omega)

end Discv5.OnDatagram
