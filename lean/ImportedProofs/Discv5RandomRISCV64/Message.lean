import ImportedProofs.Discv5RandomRISCV64.Slots
import ImportedProofs.Discv5RandomReference
import Proofs.Reference

namespace Discv5.Random.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (read64_byte)

set_option maxRecDepth 1000000
set_option maxHeartbeats 9000000

def keyAddress (s : CPU) : Addr := s.reg 9 + 112#64

def keyBytes (s : CPU) : Reference.Key :=
  fun i => s.mem.read8 (keyAddress s + BitVec.ofNat 64 i.val)

def message (s : CPU) : Crypto.Reference.ByteList :=
  ⟨64,24,Reference.message (keyBytes s) (goldWord s 32)⟩

theorem message_size (s : CPU) : (message s).bytes.size = 40 := by
  simp [message,Reference.message,Reference.littleEndian,ByteArray.size]

theorem message_layout (s : CPU) : (message s).WellFormed := by
  unfold Crypto.Reference.ByteList.WellFormed message
  change 24 ≤ 24 ∧ 24 % 8 = 0 ∧ 24 ≤ 64 ∧ (message s).bytes.size ≤ 64 - 24
  rw [message_size]
  decide

theorem message_bytes (s : CPU) (i : Fin 40) :
    ((message s).bytes.get! i.val).toBitVec = s.mem.read8 (keyAddress s + BitVec.ofNat 64 i.val) := by
  obtain ⟨i,bound⟩ := i
  unfold message Reference.message Reference.littleEndian
  change ((((List.ofFn (keyBytes s) ++ List.ofFn _).map UInt8.ofBitVec).toArray)[i]!).toBitVec = _
  rw [List.getElem!_toArray,getElem!_pos _ _ (by simp; omega)]
  simp only [List.getElem_map,UInt8.toBitVec_ofBitVec]
  by_cases small : i < 32
  · rw [List.getElem_append_left (by simpa only [List.length_ofFn]),List.getElem_ofFn]
    rfl
  · rw [List.getElem_append_right (by simp only [List.length_ofFn]; omega),List.getElem_ofFn,read64_byte]
    rw [Fin.val_mk,List.length_ofFn]
    have a : s.reg 9 + BitVec.ofNat 64 (112 + 32) = keyAddress s + BitVec.ofNat 64 32 := by
      unfold keyAddress
      rw [BitVec.add_assoc]
      rfl
    change s.mem.read8 (s.reg 9 + BitVec.ofNat 64 (112 + 32) + BitVec.ofNat 64 (i - 32)) = _
    rw [a,BitVec.add_assoc,← BitVec.ofNat_add,show 32 + (i-32) = i by omega]

theorem staged_message (linked : LinkedImage) (s : CPU) (apart : scratchApart s) (i : Fin 40) :
    (staged linked s).mem.read8 (s.reg 2 + BitVec.ofNat 64 (136 + i.val)) =
      ((message s).bytes.get! i.val).toBitVec := by
  let word := i.val / 8
  let lane : Fin 8 := ⟨i.val % 8,by omega⟩
  have wordLimit : word < 5 := by have := i.isLt; dsimp [word]; omega
  have describes : 136 + i.val = (136 + 8 * word) + lane.val := by
    dsimp [word,lane]
    omega
  have valid : 136 + 8 * word ∈ payloadSlots := by
    have choices : word = 0 ∨ word = 1 ∨ word = 2 ∨ word = 3 ∨ word = 4 := by omega
    rcases choices with eq | eq | eq | eq | eq <;> rw [eq] <;> decide +kernel
  have stored := congrArg (fun v : Addr => v.extractLsb' (8 * lane.val) 8)
    (payload_slot linked s apart (136 + 8 * word) valid)
  have offset : slotValue s (136 + 8 * word) = goldWord s (8 * word) := by
    simp only [slotValue,if_neg (by omega : 136 + 8 * word ≠ 112),
      if_neg (by omega : 136 + 8 * word ≠ 120),if_neg (by omega : 136 + 8 * word ≠ 128)]
    rw [show 136 + 8 * word - 136 = 8 * word by omega]
  change ((staged linked s).mem.read64 (s.reg 2 + BitVec.ofNat 64 (136 + 8 * word))).extractLsb'
    (8 * lane.val) 8 = (slotValue s (136 + 8 * word)).extractLsb' (8 * lane.val) 8 at stored
  rw [offset] at stored
  change _ = (s.mem.read64 (s.reg 9 + BitVec.ofNat 64 (112 + 8 * word))).extractLsb'
    (8 * lane.val) 8 at stored
  rw [read64_byte,read64_byte] at stored
  rw [describes,BitVec.ofNat_add,← BitVec.add_assoc,message_bytes]
  change _ = s.mem.read8 (s.reg 9 + BitVec.ofNat 64 112 + BitVec.ofNat 64 i.val)
  rw [stored,BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add]
  have idx : 112 + 8 * word + lane.val = 112 + i.val := by dsimp [word,lane]; omega
  rw [idx]

theorem digest_reference (s : CPU) :
    EthLib.Base.packBytes (Crypto.Reference.sha256 (message s)).2 =
      Reference.block (keyBytes s) (goldWord s 32) := by
  exact Crypto.Reference.sha256_matches_fips _ (by rw [message_size]; decide)

end Discv5.Random.RISCV64
