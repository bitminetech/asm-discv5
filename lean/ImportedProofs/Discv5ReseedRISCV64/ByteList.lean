import ImportedProofs.Discv5ReseedRISCV64.Resume
import Proofs.Reference

namespace Discv5.Reseed.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (memoryBytes32)

set_option maxRecDepth 17000
set_option maxHeartbeats 6000000

abbrev Bytes32 := Vector UInt8 32

def byteView (m : Memory) (address : Addr) : Bytes32 :=
  Vector.ofFn fun i => UInt8.ofBitVec (m.read8 (address + BitVec.ofNat 64 i.val))

def oldKey (s : CPU) : Bytes32 := byteView s.mem (s.reg 10 + 112#64)
def entropy (s : CPU) : Bytes32 := byteView s.mem (s.reg 11)

def reseedBytes (s : CPU) : ByteArray := ⟨(oldKey s ++ entropy s).toArray⟩

def reseedMessage (s : CPU) : Crypto.Reference.ByteList := ⟨88, 24, reseedBytes s⟩

theorem reseed_length (s : CPU) : (reseedMessage s).bytes.size = 64 := by
  simp [reseedMessage, reseedBytes, ByteArray.size]

theorem reseed_wellFormed (s : CPU) : (reseedMessage s).WellFormed := by
  unfold Crypto.Reference.ByteList.WellFormed
  rw [reseed_length]
  change 24 ≤ 24 ∧ 24 % 8 = 0 ∧ 24 ≤ 88 ∧ 64 ≤ 88 - 24
  decide

def reseedReference (s : CPU) : Bytes32 := (Crypto.Reference.sha256 (reseedMessage s)).2

theorem reseed_matches_fips (s : CPU) :
    EthLib.Base.packBytes (reseedReference s) = EthLib.Cryptography.Hash.Sha256.Spec.hash (reseedBytes s) := by
  have domain : (reseedMessage s).bytes.size < 2^61 := by rw [reseed_length]; decide
  exact Crypto.Reference.sha256_matches_fips _ domain

theorem key_element (s : CPU) (i : Fin 32) :
    (oldKey s)[i.val].toBitVec = s.mem.read8 (s.reg 10 + BitVec.ofNat 64 (112 + i.val)) := by
  simp only [oldKey, byteView, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec]
  rw [BitVec.ofNat_add, BitVec.add_assoc]

theorem entropy_element (s : CPU) (i : Fin 32) :
    (entropy s)[i.val].toBitVec = s.mem.read8 (s.reg 11 + BitVec.ofNat 64 i.val) := by
  simp [entropy, byteView]

theorem vectorByte (v : Vector UInt8 n) (i : Fin n) :
    (ByteArray.mk v.toArray).get! i.val = v[i.val] := by
  change v.toArray[i.val]! = v[i.val]
  have inside : i.val < v.toArray.size := by simp [i.isLt]
  exact (getElem!_pos v.toArray i.val inside).trans (Vector.getElem_toArray _)

attribute [local irreducible] oldKey entropy

theorem message_key (s : CPU) (i : Fin 32) :
    ((reseedMessage s).bytes.get! i.val).toBitVec =
     s.mem.read8 (s.reg 10 + BitVec.ofNat 64 (112 + i.val)) := by
  have bound : i.val < 64 := by have := i.isLt; omega
  have loaded := congrArg UInt8.toBitVec (vectorByte (oldKey s ++ entropy s) ⟨i.val, bound⟩)
  change ((reseedMessage s).bytes.get! i.val).toBitVec = ((oldKey s ++ entropy s)[i.val]).toBitVec at loaded
  rw [loaded, Vector.getElem_append_left i.isLt]
  exact key_element s i

theorem message_entropy (s : CPU) (i : Fin 32) :
    ((reseedMessage s).bytes.get! (32 + i.val)).toBitVec =
     s.mem.read8 (s.reg 11 + BitVec.ofNat 64 i.val) := by
  have bound : 32 + i.val < 64 := by have := i.isLt; omega
  have loaded := congrArg UInt8.toBitVec (vectorByte (oldKey s ++ entropy s) ⟨32 + i.val, bound⟩)
  change ((reseedMessage s).bytes.get! (32 + i.val)).toBitVec =
    ((oldKey s ++ entropy s)[32 + i.val]).toBitVec at loaded
  rw [loaded, Vector.getElem_append_right bound (by omega : 32 ≤ 32 + i.val)]
  simpa only [Nat.add_sub_cancel_left] using entropy_element s i

end Discv5.Reseed.RISCV64
