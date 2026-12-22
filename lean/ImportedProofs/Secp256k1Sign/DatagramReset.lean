import ImportedProofs.Secp256k1Sign.DatagramDecoder

namespace Discv5.OnDatagram

open Arm64 (Memory)
open Crypto.ARM64.Imported (read8_write64_outside_ne)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (read64_byte)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

attribute [local irreducible] Memory.write64 Memory.read64 Memory.read8

def reset (m : Memory) (p : Word) := writePrefix m (p+5472) 0

theorem reset_empty (m : Memory) (p : Word) :
    EncodedByteList (reset m p) (p+5472) ⟨1304,24,ByteArray.empty⟩ := by
  have ready := prefix_valid m (p+5472) 0
  refine ⟨ready.size,ready.start,ready.count,?_⟩
  intro j
  exact (Nat.not_lt_zero _ j.isLt).elim

theorem reset_outside (m : Memory) (p q : Word)
    (out : ∀ j < 24, q ≠ p+5472+BitVec.ofNat 64 j) :
    (reset m p).read8 q = m.read8 q := by
  unfold reset writePrefix
  rw [read8_write64_outside_ne,read8_write64_outside_ne,read8_write64_outside_ne]
  · intro k
    simpa only [BitVec.ofNat_add,← BitVec.add_assoc] using out (16+k.val) (by omega)
  · exact fun k => out k.val (by omega)
  · intro k
    simpa only [BitVec.ofNat_add,← BitVec.add_assoc] using out (8+k.val) (by omega)

theorem reset_flag (m : Memory) (p : Word) : (reset m p).read64 (p+168) = m.read64 (p+168) := by
  apply read64_from_bytes
  intro k
  rw [Action.littleByte,read64_byte]
  apply reset_outside
  intro j hj eq
  have ix : 168 + k.val = 5472 + j := by
    have same : p+BitVec.ofNat 64 (168+k.val) = p+BitVec.ofNat 64 (5472+j) := by
      simpa only [BitVec.ofNat_add,← BitVec.add_assoc] using eq
    have h := congrArg (fun v : Word => (v-p).toNat) same
    simp only [BitVec.add_comm p,BitVec.add_sub_cancel] at h
    simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 168+k.val < 2^64 by omega),
      Nat.mod_eq_of_lt (show 5472+j < 2^64 by omega)] using h
  omega

theorem selected {b : Buffers} {i : Input} {m : Memory} {pc back sp : Word} {d : Delivery}
    (h : Flag (b.decoder pc back sp) i m) (deliver : reference i = some d) :
    fromFlag ((reset m b.scratch).read64 (b.scratch+168)) = d.destination :=
  (congrArg fromFlag (reset_flag m b.scratch)).trans (h.select deliver)

end Discv5.OnDatagram
