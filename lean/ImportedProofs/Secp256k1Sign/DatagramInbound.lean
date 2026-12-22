import ImportedProofs.Secp256k1Sign.DatagramFields
import Proofs.HMACSHA256.EncodedByteList

namespace Discv5.OnDatagram

open Arm64 (Memory)
open Crypto.ARM64.Imported (write64_byte read8_write64_outside_ne)
open Discv5.RecordBuild.Change (window direct_unique)
open Crypto.HMACSHA256 (EncodedByteList)

set_option maxRecDepth 36000
set_option maxHeartbeats 4800000

def Input.inbound (i : Input) : Crypto.Reference.ByteList := ⟨1304,24,i.packet⟩

theorem Input.Valid.wellFormed {i : Input} (valid : i.Valid) : i.inbound.WellFormed :=
  ⟨by change 24 ≤ 24; decide,by change 24 % 8 = 0; decide,by change 24 ≤ 1304; decide,valid.2⟩

def writePrefix (m : Memory) (p len : Word) :=
  ((m.write64 (p+16) len).write64 p 1304).write64 (p+8) 24

structure Prefix (m : Memory) (p : Word) (len : Word) : Prop where
  size : m.read64 p = 1304
  start : m.read64 (p+8) = 24
  count : m.read64 (p+16) = len

private theorem write_at (m : Memory) (p v : Word) :
    (m.write64 p v).read64 p = v :=
  read64_from_bytes _ _ _ (write64_byte m p v)

private theorem write_away (m : Memory) (p v : Word) (a d : Nat) (ha : a+8 ≤ 24)
    (hd : d+8 ≤ 24) (apart : a+8 ≤ d ∨ d+8 ≤ a) :
    (m.write64 (p + BitVec.ofNat 64 d) v).read64 (p + BitVec.ofNat 64 a) =
      m.read64 (p + BitVec.ofNat 64 a) := by
  apply read64_from_bytes
  intro k
  rw [Action.littleByte,Crypto.HMACSHA256.ARM64.read64_byte]
  apply read8_write64_outside_ne
  intro j eq
  have := direct_unique p (a+k.val) (by omega) (d+j.val) (by omega) (by
    simpa only [id,BitVec.ofNat_add,← BitVec.add_assoc] using eq)
  omega

theorem prefix_valid (m : Memory) (p len : Word) : Prefix (writePrefix m p len) p len := by
  constructor
  · have a := write_away ((m.write64 (p+16) len).write64 p 1304) p 24 0 8
      (by decide) (by decide) (by decide)
    simpa [writePrefix,write_at] using a
  · exact write_at _ _ _
  · have a := write_away ((m.write64 (p+16) len).write64 p 1304) p 24 16 8
      (by decide) (by decide) (by decide)
    have b := write_away (m.write64 (p+16) len) p 1304 16 0
      (by decide) (by decide) (by decide)
    simp only [BitVec.ofNat_eq_ofNat,BitVec.add_zero] at a b
    exact a.trans (b.trans (write_at _ _ _))

variable {m n : Memory} {b : Buffers} {i : Input} {p len : Word}

theorem Prefix.preserved (h : Prefix m p len)
    (same : ∀ j < 24, window n.read8 p j = window m.read8 p j) : Prefix n p len := by
  have stable (a : Nat) (ha : a+8 ≤ 24) :
      n.read64 (p+BitVec.ofNat 64 a) = m.read64 (p+BitVec.ofNat 64 a) := by
    apply read64_from_bytes
    intro k
    rw [Action.littleByte,Crypto.HMACSHA256.ARM64.read64_byte]
    simpa only [window,BitVec.ofNat_add,← BitVec.add_assoc] using same (a+k.val) (by omega)
  have first := stable 0 (by decide)
  simp only [BitVec.add_zero] at first
  exact ⟨first.trans h.size,(stable 8 (by decide)).trans h.start,(stable 16 (by decide)).trans h.count⟩

theorem Payload.encoded (h : Payload b i m.read8)
    (pre : Prefix m (b.scratch+8080) (BitVec.ofNat 64 i.packet.size)) :
    EncodedByteList m (b.scratch+8080) i.inbound := by
  refine ⟨pre.size,pre.start,pre.count,?_⟩
  intro k
  change m.read8 (b.scratch+8080+BitVec.ofNat 64 (24+k.val)) = i.packet[k.val]!.toBitVec
  rw [getElem!_pos i.packet k.val (show k.val < i.packet.size from k.isLt),BitVec.ofNat_add,← BitVec.add_assoc,BitVec.add_assoc b.scratch 8080]
  exact h _ k.isLt

end Discv5.OnDatagram
