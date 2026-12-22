import ImportedProofs.Secp256k1Sign.DatagramInbound
import ImportedProofs.Secp256k1Sign.DatagramCopy

namespace Discv5.OnDatagram

open Arm64 (Memory)
open Crypto.ARM64.Imported (read8_write64_outside_ne)
open Discv5.RecordBuild.Change (window direct_unique)
open OnWhoareyou (Copied)

set_option maxHeartbeats 3600000
set_option maxRecDepth 36000

def packetMemory (m : Memory) (b : Buffers) :=
  writePrefix m (b.scratch+8080) (m.read64 (b.event+48))

def Apart (a : Word) (na : Nat) (b : Word) (nb : Nat) :=
  ∀ x < na, ∀ y < nb, a + BitVec.ofNat 64 x ≠ b + BitVec.ofNat 64 y

variable {m n : Memory} {b : Buffers} {i : Input}

attribute [local irreducible] Memory.read64 Memory.write64 Memory.read8

theorem packet_outside (m : Memory) (b : Buffers) (q : Word)
    (out : ∀ j < 24, q ≠ b.scratch+8080+BitVec.ofNat 64 j) :
    (packetMemory m b).read8 q = m.read8 q := by
  unfold packetMemory writePrefix
  rw [read8_write64_outside_ne,read8_write64_outside_ne,read8_write64_outside_ne]
  · intro k
    simpa only [BitVec.ofNat_add,← BitVec.add_assoc] using out (16+k.val) (by omega)
  · exact fun k => out k.val (by omega)
  · intro k
    simpa only [BitVec.ofNat_add,← BitVec.add_assoc] using out (8+k.val) (by omega)

theorem packet_length (h : Encoded b i m.read8)
    (sep : Apart (b.event+48) 8 (b.scratch+8080) 24) :
    ((packetMemory m b).read64 (b.event+48)).toNat = i.packet.size % 2^64 := by
  have eq : (packetMemory m b).read64 (b.event+48) = BitVec.ofNat 64 i.packet.size := by
    apply read64_from_bytes
    intro k
    exact (packet_outside m b _ (sep k.val k.isLt)).trans (h.count k.val k.isLt)
  rw [eq,BitVec.toNat_ofNat]

theorem staged (h : Encoded b i m.read8)
    (sep : Apart (b.event+48) 8 (b.scratch+8080) 24) (valid : i.Valid) :
    Prefix (packetMemory m b) (b.scratch+8080) (BitVec.ofNat 64 i.packet.size) ∧
    ((packetMemory m b).read64 (b.event+48)).toNat = i.packet.size := by
  have fit : i.packet.size < 2^64 := Nat.lt_of_le_of_lt valid.2 (by decide)
  exact ⟨by rw [packetMemory,h.length]; exact prefix_valid _ _ _,
    (packet_length h sep).trans (Nat.mod_eq_of_lt fit)⟩

private theorem apart_payload (p : Word) (x y : Nat) (hx : x < 24) (hy : y < 1280) :
    p+8080+BitVec.ofNat 64 x ≠ p+8104+BitVec.ofNat 64 y := by
  intro eq
  have same : p+8080+BitVec.ofNat 64 x = p+8080+BitVec.ofNat 64 (24+y) := by
    conv => rhs; rw [BitVec.ofNat_add,← BitVec.add_assoc,BitVec.add_assoc p 8080]
    exact eq
  have h := direct_unique (p+8080) x (by omega) (24+y) (by omega) same
  omega

theorem inbound_copy {physical : Word → Word} (valid : i.Valid)
    (data : Encoded b i m.read8)
    (pre : Prefix m (b.scratch+8080) (BitVec.ofNat 64 i.packet.size))
    (injective : ∀ x < 24, ∀ y < i.packet.size,
      physical (b.scratch+8080+BitVec.ofNat 64 x) = physical (b.scratch+8104+BitVec.ofNat 64 y) →
      b.scratch+8080+BitVec.ofNat 64 x = b.scratch+8104+BitVec.ofNat 64 y)
    (step : Copied physical m.read8 n.read8 (b.scratch+8104) (b.event+56) i.packet.size) :
    Crypto.HMACSHA256.EncodedByteList n (b.scratch+8080) i.inbound := by
  have copied : Payload b i n.read8 := data.copy_payload step
  refine Payload.encoded (m := n) copied (Prefix.preserved (n := n) pre ?_)
  intro x hx
  refine step.frame (b.scratch+8080+BitVec.ofNat 64 x) ?_
  intro y hy eq
  exact apart_payload b.scratch x y hx (Nat.lt_of_lt_of_le hy valid.2) (injective x hx y hy eq)

end Discv5.OnDatagram
