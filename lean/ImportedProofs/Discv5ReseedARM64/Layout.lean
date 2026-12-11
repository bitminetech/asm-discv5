import ImportedProofs.Discv5ReseedARM64.Prepare

namespace Discv5.Reseed.ARM64
open Arm64 Crypto.ARM64.Imported

def localStackBytes : Nat := 192
def shaStackBytes : Nat := 416
def totalStackBytes : Nat := localStackBytes + shaStackBytes

def privateSP (s : State) : Word := s.sp - BitVec.ofNat 64 localStackBytes

def entropyAddress (s : State) : Word := s.readReg64 .x1

theorem message_byte_unfold (s : State) (i : Nat) :
    (message s).bytes.get! i = (initialKey s ++ initialEntropy s).toArray[i]! := rfl

theorem concat_byte (key entropy : Bytes32) (i : Fin 64) :
    ((key ++ entropy).toArray[i.val]!).toBitVec =
      if h : i.val < 32 then (key[i.val]'h).toBitVec
      else (entropy[i.val - 32]'(by have := i.isLt; omega)).toBitVec := by
  have fit : i.val < (key ++ entropy).toArray.size := by simpa only [Vector.size_toArray] using i.isLt
  rw [getElem!_pos (key ++ entropy).toArray i.val fit]
  simp only [Vector.getElem_toArray]
  by_cases first : i.val < 32
  · rw [dif_pos first, Vector.getElem_append_left first]
  · rw [dif_neg first, Vector.getElem_append_right i.isLt (by omega)]

theorem key_byte (s : State) (i : Fin 32) :
    ((initialKey s)[i.val]'i.isLt).toBitVec =
      s.mem.read8 (keyAddress s + BitVec.ofNat 64 i.val) := by simp only [initialKey, fromMemory, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec]

theorem message_byte (s : State) (i : Fin 64) :
    ((message s).bytes.get! i.val).toBitVec =
      if i.val < 32 then s.mem.read8 (keyAddress s + BitVec.ofNat 64 i.val)
      else s.mem.read8 (entropyAddress s + BitVec.ofNat 64 (i.val - 32)) := by
  rw [message_byte_unfold, concat_byte _ _ i]
  by_cases first : i.val < 32
  · rw [dif_pos first, if_pos first]
    exact key_byte s ⟨i.val, first⟩
  · rw [dif_neg first, if_neg first]
    simp only [initialEntropy, fromMemory, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec, entropyAddress]

def header (branch : BitVec 32) : List (BitVec 32) :=
  ((words branch).toList.drop 9).take 6

def payload (branch : BitVec 32) : List (BitVec 32) :=
  ((words branch).toList.drop 15).take 8

theorem exact_header (branch : BitVec 32) :
    (header branch).mapM decode = some
      (writeHeaderField 88 0 ++ writeHeaderField 24 8 ++ writeHeaderField 64 16) := by rfl

theorem exact_payload (branch : BitVec 32) :
    (payload branch).mapM decode = some
      (copyPair 19 112 24 ++ copyPair 19 128 40 ++ copyPair 1 0 56 ++ copyPair 1 16 72) := by rfl

/-- One out of the eight source words in the assembled payload. The stores
and loads use the same little-endian 64-bit decoding and encoding. -/
theorem copied_word_byte (before : Memory) (source dest : Word) (i : Fin 8) :
    (before.write64 dest (before.read64 source)).read8 (dest + BitVec.ofNat 64 i.val) =
      before.read8 (source + BitVec.ofNat 64 i.val) := by
  rw [write64_byte, read64_byte]

end Discv5.Reseed.ARM64
