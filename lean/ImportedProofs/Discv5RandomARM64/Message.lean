import ImportedProofs.Discv5RandomARM64.PreparedData
import ImportedProofs.Discv5RandomReference

namespace Discv5.Random.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Reseed.ARM64 (Word read64_byte)

def keyAddress (s : State) : Word := s.readReg64 .x19 + 112#64

def keyBytes (s : State) : Reference.Key :=
  fun i => s.mem.read8 (keyAddress s + BitVec.ofNat 64 i.val)

def message (s : State) : Crypto.Reference.ByteList :=
  { size := 64, offset := 24, bytes := Reference.message (keyBytes s) (s.mem.read64 (counterAddress s)) }

theorem message_size (s : State) : (message s).bytes.size = 40 := by
  simp [message, Reference.message, Reference.littleEndian, ByteArray.size]

theorem message_layout (s : State) : (message s).WellFormed := by
  unfold Crypto.Reference.ByteList.WellFormed message
  change 24 ≤ 24 ∧ 24 % 8 = 0 ∧ 24 ≤ 64 ∧ (message s).bytes.size ≤ 64 - 24
  rw [message_size]
  decide

theorem message_bytes (s : State) (i : Fin 40) :
    ((message s).bytes.get! i.val).toBitVec = s.mem.read8 (keyAddress s + BitVec.ofNat 64 i.val) := by
  obtain ⟨i,bound⟩ := i
  unfold message Reference.message Reference.littleEndian
  change ((((List.ofFn (keyBytes s) ++ List.ofFn _).map UInt8.ofBitVec).toArray)[i]!).toBitVec = _
  rw [List.getElem!_toArray, getElem!_pos _ _ (by simp; omega)]
  simp only [List.getElem_map, UInt8.toBitVec_ofBitVec]
  by_cases small : i < 32
  · rw [List.getElem_append_left (by simpa only [List.length_ofFn]), List.getElem_ofFn]
    rfl
  · rw [List.getElem_append_right (by simp only [List.length_ofFn]; omega), List.getElem_ofFn, read64_byte]
    rw [Fin.val_mk, List.length_ofFn]
    have address : counterAddress s = keyAddress s + BitVec.ofNat 64 32 := by
      unfold counterAddress keyAddress
      rw [BitVec.add_assoc]
      rfl
    rw [address, BitVec.add_assoc, ← BitVec.ofNat_add, show 32 + (i - 32) = i by omega]

theorem prepared_has_message (s : State) (key : KeyAccess s) (counter : CounterAccess s)
    (apart : ∀ i : Fin 40, 8 ≤ (s.sp + BitVec.ofNat 64 (24 + i.val) - counterAddress s).toNat)
    (i : Fin 40) :
    (prepared s).mem.read8 (s.sp + BitVec.ofNat 64 (24 + i.val)) =
      ((message s).bytes.get! i.val).toBitVec := by
  have bound := i.isLt
  let slot : Fin 8 := ⟨3 + i.val / 8, by omega⟩
  let k : Fin 8 := ⟨i.val % 8, by omega⟩
  have address : s.sp + BitVec.ofNat 64 (24 + i.val) =
      s.sp + BitVec.ofNat 64 (8 * slot.val) + BitVec.ofNat 64 k.val := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have idx : 24 + i.val = 8 * slot.val + k.val := by dsimp [slot,k]; omega
    rw [idx]
  rw [address, prepared_input_byte s key counter slot k (by rw [← address]; exact apart i), message_bytes]
  by_cases last : slot.val = 7
  · rw [inputWord, if_pos last, read64_byte]
    have base : counterAddress s = keyAddress s + 32#64 := by
      unfold counterAddress keyAddress
      rw [BitVec.add_assoc]
      rfl
    have idx : 32 + k.val = i.val := by dsimp [slot] at last; dsimp [k]; omega
    rw [base, BitVec.add_assoc]
    change s.mem.read8 (keyAddress s + (BitVec.ofNat 64 32 + BitVec.ofNat 64 k.val)) = _
    rw [← BitVec.ofNat_add, idx]
  · have low : ¬ slot.val < 3 := by dsimp [slot]; omega
    rw [inputWord, if_neg last, messageWord, if_neg low, read64_byte]
    unfold sourceWordAddress keyAddress
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
    have idx : 112 + 8 * (slot.val - 3) + k.val = 112 + i.val := by dsimp [slot,k]; omega
    change s.mem.read8 (s.readReg64 .x19 + BitVec.ofNat 64 (112 + 8 * (slot.val - 3) + k.val)) =
      s.mem.read8 (s.readReg64 .x19 + BitVec.ofNat 64 (112 + i.val))
    rw [idx]

theorem digest_reference (s : State) :
    EthLib.Base.packBytes (Crypto.Reference.sha256 (message s)).2 =
      Reference.block (keyBytes s) (s.mem.read64 (counterAddress s)) := by
  have bound : (message s).bytes.size < 2^61 := by rw [message_size]; decide
  exact (Crypto.ARM64.sha256.equal.referenceAndSafety.1 (message s) bound).1

end Discv5.Random.ARM64
