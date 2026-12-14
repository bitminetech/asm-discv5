import ImportedProofs.Discv5PacketDecode.RISCV64.MaskArgs
import ImportedProofs.Discv5ReseedRISCV64.Slots

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64
open Discv5.Reseed.RISCV64 (wordFold read_wordFold)
open Crypto.HMACSHA256 (EncodedByteList)

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

def descriptorWords : List (Reg × Nat) := [(5,128), (1,112), (2,120), (0,648), (1,632), (2,640)]
def descriptorWord (s : CPU) (r : Reg) : Addr :=
  if r = 1#5 then 520#64 else if r = 2#5 then 24#64 else if r = 5#5 then s.reg 5 else 0#64

theorem descriptor_words (s : CPU) :
    descriptorMemory s = descriptorWords.foldl (wordFold (s.reg 2) (descriptorWord s)) s.mem := rfl

private theorem descriptor_words_disjoint (slot : Reg × Nat) (member : slot ∈ descriptorWords) :
    ∀ a ∈ descriptorWords, a ≠ slot → ∀ i j : Fin 8,
      BitVec.ofNat 64 slot.2 + BitVec.ofNat 64 i.val ≠
      BitVec.ofNat 64 a.2 + BitVec.ofNat 64 j.val := by
  simp only [descriptorWords, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro a member different
    simp only [descriptorWords, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact False.elim (different rfl) | decide +kernel

theorem descriptor_words_read (s : CPU) (slot : Reg × Nat) (member : slot ∈ descriptorWords) :
    (descriptorMemory s).read64 (s.reg 2 + BitVec.ofNat 64 slot.2) = descriptorWord s slot.1 := by
  rw [descriptor_words]
  exact read_wordFold descriptorWords (s.reg 2) (descriptorWord s) s.mem slot member
    (descriptor_words_disjoint slot member)

theorem descriptor_memory_fields (s : CPU) :
    (descriptorMemory s).read64 (s.reg 2 + 112#64) = 520#64 ∧
    (descriptorMemory s).read64 (s.reg 2 + 120#64) = 24#64 ∧
    (descriptorMemory s).read64 (s.reg 2 + 128#64) = s.reg 5 ∧
    (descriptorMemory s).read64 (s.reg 2 + 632#64) = 520#64 ∧
    (descriptorMemory s).read64 (s.reg 2 + 640#64) = 24#64 ∧
    (descriptorMemory s).read64 (s.reg 2 + 648#64) = 0#64 :=
  ⟨descriptor_words_read s (1,112) (by decide), descriptor_words_read s (2,120) (by decide),
   descriptor_words_read s (5,128) (by decide), descriptor_words_read s (1,632) (by decide),
   descriptor_words_read s (2,640) (by decide), descriptor_words_read s (0,648) (by decide)⟩

end Discv5.PacketDecode.RISCV64
