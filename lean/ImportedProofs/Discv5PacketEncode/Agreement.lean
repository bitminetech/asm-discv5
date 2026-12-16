import ImportedProofs.Discv5PacketEncode.Retained
import ImportedProofs.Discv5PacketEncode.Updates

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Crypto.Baseline (Address Region)
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Arm64 (Memory)

set_option maxHeartbeats 2400000

structure SameBytes (m n : Memory) (r : Region) : Prop where
  valid : r.Valid
  byte : ∀ p, r.Contains p → n.read8 p = m.read8 p

namespace SameBytes

variable {m n t : Memory} {r d : Region}

theorem refl (m : Memory) (valid : r.Valid) : SameBytes m m r :=
  ⟨valid,fun _ _ => rfl⟩

theorem trans (x : SameBytes m n r) (y : SameBytes n t r) : SameBytes m t r :=
  ⟨x.valid,fun p h => (y.byte p h).trans (x.byte p h)⟩

theorem inside (x : SameBytes m n r) (h : Segment.Inside d r) : SameBytes m n d :=
  ⟨h.1,fun p hp => x.byte p (h.2 p hp)⟩

theorem slice (x : SameBytes m n r) {off len : Nat} (fit : off + len ≤ r.bytes) :
    SameBytes m n ⟨r.base + BitVec.ofNat 64 off,len⟩ :=
  x.inside (Segment.slice x.valid fit)

theorem octet (x : SameBytes m n r) (k : Nat) (h : k < r.bytes) :
    n.read8 (r.base + BitVec.ofNat 64 k) = m.read8 (r.base + BitVec.ofNat 64 k) :=
  x.byte _ (caller_region_contains_offset _ x.valid k h)

theorem word (x : SameBytes m n r) (off : Nat) (h : off + 8 ≤ r.bytes) :
    n.read64 (r.base + BitVec.ofNat 64 off) = m.read64 (r.base + BitVec.ofNat 64 off) := by
  apply read64_agrees
  intro k hk
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact x.octet _ (by omega)

theorem first (x : SameBytes m n r) (h : 8 ≤ r.bytes) : n.read64 r.base = m.read64 r.base :=
  read64_agrees (fun k hk => x.octet k (by omega))

theorem bytes (x : SameBytes m n r) {xs : List UInt8} (off : Nat)
    (h : off + xs.length ≤ r.bytes) (data : Bytes m (r.base + BitVec.ofNat 64 off) xs) :
    Bytes n (r.base + BitVec.ofNat 64 off) xs := by
  refine data.transfer ?_
  intro k hk
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact x.octet _ (by omega)

theorem initial_bytes (x : SameBytes m n r) {xs : List UInt8}
    (h : xs.length ≤ r.bytes) (data : Bytes m r.base xs) : Bytes n r.base xs :=
  data.transfer (fun k hk => x.octet k (by omega))

theorem list (x : SameBytes m n r) {v : ByteList} (wf : v.WellFormed) (fit : v.size ≤ r.bytes)
    (data : EncodedByteList m r.base v) : EncodedByteList n r.base v := by
  obtain ⟨header,_,offset,payload⟩ := wf
  refine ⟨(x.first (by omega)).trans data.size,(x.word 8 (by omega)).trans data.offset,
    (x.word 16 (by omega)).trans data.count,fun k => ?_⟩
  exact (x.octet _ (by have := k.isLt; omega)).trans (data.bytes k)

theorem descriptor (x : SameBytes m n r) {cap count : Nat} (fit : 24 ≤ r.bytes)
    (data : Descriptor m r.base cap count) : Descriptor n r.base cap count :=
  data.preserved (fun k hk => x.octet k (by omega))

end SameBytes

variable {m n : Memory} {l : Layout} {f : Frame} {i : Input} {a : Authdata}
  {image : Address → Prop} {j : Fin 8}

theorem Retained.memory {α : Type} {before after : Address → α}
    (keep : Retained l f image j before after)
    (read : ∀ p, after p = before p → n.read8 p = m.read8 p) :
    Retained l f image j m.read8 n.read8 :=
  ⟨fun p hp stack link off => read p (keep.same p hp stack link off)⟩

theorem Retained.ranges (keep : Retained l f image j m.read8 n.read8)
    (w : Workspace l f i image) :
    SameBytes m n l.header ∧ SameBytes m n l.packet ∧
    ∀ k : Fin 8, 2 ≤ k.val → k ≠ j → SameBytes m n (f.area k) :=
  ⟨⟨w.valid.header.1,keep.header w⟩,⟨w.valid.packet.1,keep.packet w⟩,
    fun k hi other => ⟨(w.stack.area_address k).2.1,keep.area w.stack hi other⟩⟩

end Discv5.PacketEncode
