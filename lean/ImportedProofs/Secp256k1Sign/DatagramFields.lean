import ImportedProofs.Secp256k1Sign.DatagramInput
import Proofs.HMACSHA256.ARM64Memory

namespace Discv5.OnDatagram

open Arm64 (Memory)
open Crypto.ARM64.Imported (write64_byte read8_write64_outside_ne read8_write8)
open Discv5.RecordBuild.Change (window direct_unique)
open Crypto.HMACSHA256.ARM64 (read64_byte)

set_option maxRecDepth 24000
set_option maxHeartbeats 3400000

variable {b : Buffers} {i : Input} {m : Memory}

theorem read64_from_bytes (m : Memory) (a w : Word)
    (bytes : ∀ j : Fin 8, m.read8 (a + BitVec.ofNat 64 j.val) = Action.littleByte w j.val) :
    m.read64 a = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit bound
  let k : Fin 8 := ⟨bit/8,by omega⟩
  have same := congrArg (fun u : BitVec 8 => u.getLsbD (bit%8))
    ((read64_byte m a k).trans (bytes k))
  simp only [Action.littleByte,BitVec.getLsbD_extractLsb',Nat.mod_lt bit (by decide : 0 < 8),
    decide_true,Bool.true_and,k] at same
  simpa only [Nat.div_add_mod] using same

theorem FromEvent.family (h : FromEvent b i m.read8) :
    m.read64 (b.scratch + 40) = i.sender.family := by
  apply read64_from_bytes
  intro k
  have j := h ⟨8+k.val, by omega⟩
  simp only [window, Endpoint.byte, Nat.not_lt.mpr (show 8 ≤ 8+k.val by omega), if_false,
    if_pos (show 8+k.val < 16 by omega), Nat.add_sub_cancel_left, BitVec.ofNat_add,
    ← BitVec.add_assoc] at j
  rw [BitVec.add_assoc b.scratch 32] at j
  exact j

theorem Encoded.length (h : Encoded b i m.read8) :
    m.read64 (b.event + 48) = BitVec.ofNat 64 i.packet.size :=
  read64_from_bytes _ _ _ (fun k => h.count k.val k.isLt)

def zeroTail (m : Memory) (p : Word) := (m.write32 (p+52) 0).write64 (p+56) 0

theorem zero_bytes (m : Memory) (p : Word) (j : Nat) (hj : j < 12) :
    window (zeroTail m p).read8 (p+52) j = 0 := by
  by_cases high : 4 ≤ j
  · let k : Fin 8 := ⟨j-4,by omega⟩
    have idx : j = 4 + k.val := by dsimp [k]; omega
    rw [window,idx,BitVec.ofNat_add,← BitVec.add_assoc,BitVec.add_assoc p 52]
    exact (write64_byte (m.write32 (p+52) 0) (p+56) 0 k).trans (by simp)
  · unfold window zeroTail
    rw [read8_write64_outside_ne]
    · have bound : j < 4 := by omega
      interval_cases j <;> simp [Memory.write32,read8_write8,BitVec.add_assoc]
    · intro k eq
      have := direct_unique p (52+j) (by omega) (56+k.val) (by omega) (by
        simpa only [id,BitVec.ofNat_add,← BitVec.add_assoc] using eq)
      omega

theorem zero_keep (m : Memory) (p : Word) (j : Nat) (hj : j < 20) :
    window (zeroTail m p).read8 (p+32) j = window m.read8 (p+32) j := by
  unfold window zeroTail
  rw [read8_write64_outside_ne]
  · have apart (k : Nat) (hk : k < 4) :
        p+32+BitVec.ofNat 64 j ≠ p+52+BitVec.ofNat 64 k := by
      intro eq
      have := direct_unique p (32+j) (by omega) (52+k) (by omega) (by
        simpa only [id,BitVec.ofNat_add,← BitVec.add_assoc] using eq)
      omega
    simp only [Memory.write32,read8_write8,if_neg (apart 3 (by decide)),
      if_neg (apart 2 (by decide)),if_neg (apart 1 (by decide))]
    exact if_neg (by simpa using apart 0 (by decide))
  · intro k eq
    have := direct_unique p (32+j) (by omega) (56+k.val) (by omega) (by
      simpa only [id,BitVec.ofNat_add,← BitVec.add_assoc] using eq)
    omega

def normalize (m : Memory) (p : Word) :=
  if m.read64 (p+40) = 4 then zeroTail m p else m

theorem FromEvent.normalized (h : FromEvent b i m.read8) :
    Canonical b i (normalize m b.scratch).read8 := by
  rw [normalize,h.family]
  split
  · exact h.ipv4 ‹_› (zero_keep _ _) (zero_bytes _ _)
  · exact h.ipv6 ‹_›

end Discv5.OnDatagram
