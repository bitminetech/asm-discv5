import ImportedProofs.Discv5ReseedX86_64.Words

namespace Discv5.Reseed.X86_64
open X86 Crypto.X86_64

def readWord (s : Cpu) (offset : Nat) : Val :=
  (withPayload s).readSize .q (locals s + BitVec.ofNat 64 offset)

theorem byteList_words (s : Cpu) (original : SourceOutside s) :
    readWord s 0 = 88#64 ∧ readWord s 8 = 24#64 ∧ readWord s 16 = 64#64 := by
  unfold readWord
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [writtenWord s original _ (by decide) (by decide)] <;> rfl

def payloadAddress (s : Cpu) (slot : Nat) : Val :=
  if slot < 4 then stateKey s + BitVec.ofNat 64 (8 * slot)
  else s.regs.get .rsi + BitVec.ofNat 64 (8 * (slot - 4))

theorem payload_word (s : Cpu) (original : SourceOutside s) (slot : Fin 8) :
    readWord s (24 + 8 * slot.val) = s.mem.readSize .q (payloadAddress s slot.val) := by
  unfold readWord
  rw [writtenWord s original _ (by omega) (by omega)]
  obtain ⟨slot, bound⟩ := slot
  interval_cases slot <;>
    simp (config := { decide := true }) [writes, spills, headerWords, sites, payloadAddress]

def sourceByte (s : Cpu) (index : Nat) : BitVec 8 :=
  if index < 32 then s.mem.read (stateKey s + BitVec.ofNat 64 index)
  else s.mem.read (s.regs.get .rsi + BitVec.ofNat 64 (index - 32))

theorem payload_byte (s : Cpu) (original : SourceOutside s) (index : Fin 64) :
    (withPayload s).read (locals s + BitVec.ofNat 64 (24 + index.val)) = sourceByte s index.val := by
  let slot : Fin 8 := ⟨index.val / 8, by have := index.isLt; omega⟩
  let within : Fin 8 := ⟨index.val % 8, Nat.mod_lt _ (by decide)⟩
  have flat : 8 * slot.val + within.val = index.val := by
    exact Nat.div_add_mod index.val 8
  calc
    (withPayload s).read (locals s + BitVec.ofNat 64 (24 + index.val)) =
        (readWord s (24 + 8 * slot.val)).extractLsb' (8 * within.val) 8 := by
      unfold readWord
      rw [byte_of_word, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc, flat]
    _ = s.mem.read (payloadAddress s slot.val + BitVec.ofNat 64 within.val) := by
      rw [payload_word s original, byte_of_word]
    _ = sourceByte s index.val := by
      have below : slot.val < 4 ↔ index.val < 32 := by
        have := within.isLt
        omega
      unfold payloadAddress sourceByte
      by_cases small : index.val < 32
      · rw [if_pos small, if_pos (below.mpr small), BitVec.add_assoc, ← BitVec.ofNat_add, flat]
      · rw [if_neg small, if_neg (mt below.mp small), BitVec.add_assoc, ← BitVec.ofNat_add]
        have slotBound : 4 ≤ slot.val := by omega
        have indexBound : 32 ≤ index.val := by omega
        have adjust : 8 * (slot.val - 4) + within.val = index.val - 32 := by
          omega
        rw [adjust]

end Discv5.Reseed.X86_64
