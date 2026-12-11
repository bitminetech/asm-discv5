import ImportedProofs.Discv5ReseedRISCV64.Wrapper
import Proofs.ARM64.ImportedPaddingFinish
import Proofs.ARM64.ImportedPaddingSuffix
import Mathlib.Tactic.IntervalCases

namespace Discv5.Reseed.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (write64_byte read8_write64_outside_ne)

set_option maxRecDepth 15000
set_option maxHeartbeats 5000000

theorem read64_of_bytes (a : Addr) (m m' : Memory)
    (bytes : ∀ i : Fin 8, m.read8 (a + BitVec.ofNat 64 i.val) =
      m'.read8 (a + BitVec.ofNat 64 i.val)) :
    m.read64 a = m'.read64 a := by
  unfold Arm64.Memory.read64
  rw [bytes ⟨0, by decide⟩, bytes ⟨1, by decide⟩, bytes ⟨2, by decide⟩, bytes ⟨3, by decide⟩,
    bytes ⟨4, by decide⟩, bytes ⟨5, by decide⟩, bytes ⟨6, by decide⟩, bytes ⟨7, by decide⟩]

theorem read64_write64 (m : Memory) (a v : Addr) : (m.write64 a v).read64 a = v := by
  unfold Arm64.Memory.read64
  rw [write64_byte m a v ⟨0, by decide⟩, write64_byte m a v ⟨1, by decide⟩,
    write64_byte m a v ⟨2, by decide⟩, write64_byte m a v ⟨3, by decide⟩,
    write64_byte m a v ⟨4, by decide⟩, write64_byte m a v ⟨5, by decide⟩,
    write64_byte m a v ⟨6, by decide⟩, write64_byte m a v ⟨7, by decide⟩]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  repeat' first | rw [BitVec.getLsbD_append] | rw [BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp (config := {decide := true})

theorem read64_write64_apart (m : Memory) (written target v : Addr)
    (apart : ∀ i j : Fin 8, target + BitVec.ofNat 64 i.val ≠ written + BitVec.ofNat 64 j.val) :
    (m.write64 written v).read64 target = m.read64 target :=
  read64_of_bytes _ _ _ (fun i => read8_write64_outside_ne _ _ _ _ (apart i))

theorem read_wordFold (locations : List (Reg × Nat)) (sp : Addr) (readRegister : Reg → Addr)
    (mem : Memory) (slot : Reg × Nat)
    (included : slot ∈ locations)
    (apart : ∀ a ∈ locations, a ≠ slot → ∀ i j : Fin 8,
      BitVec.ofNat 64 slot.2 + BitVec.ofNat 64 i.val ≠
      BitVec.ofNat 64 a.2 + BitVec.ofNat 64 j.val) :
    (locations.foldl (wordFold sp readRegister) mem).read64 (sp + BitVec.ofNat 64 slot.2) =
      readRegister slot.1 := by
  have auxiliary (l : List (Reg × Nat)) (m : Memory)
      (apart' : ∀ a ∈ l, a ≠ slot → ∀ i j : Fin 8,
        BitVec.ofNat 64 slot.2 + BitVec.ofNat 64 i.val ≠
        BitVec.ofNat 64 a.2 + BitVec.ofNat 64 j.val)
      (present : slot ∈ l ∨ m.read64 (sp + BitVec.ofNat 64 slot.2) = readRegister slot.1) :
      (l.foldl (wordFold sp readRegister) m).read64 (sp + BitVec.ofNat 64 slot.2) =
        readRegister slot.1 := by
    induction l generalizing m with
    | nil => simpa using present
    | cons head tail ih =>
      rw [List.foldl_cons]
      apply ih _ (fun a h => apart' a (List.mem_cons_of_mem _ h))
      by_cases eq : head = slot
      · right
        rw [eq]
        exact read64_write64 _ _ _
      · have whole : (wordFold sp readRegister m head).read64 (sp + BitVec.ofNat 64 slot.2) =
            m.read64 (sp + BitVec.ofNat 64 slot.2) :=
          read64_write64_apart _ _ _ _ (fun i j same => apart' head List.mem_cons_self eq i j
            ((BitVec.add_right_inj sp).mp (by simpa only [BitVec.add_assoc] using same)))
        rw [whole]
        exact present.imp_left (fun h => (List.mem_cons.mp h).resolve_left (Ne.symm eq))
  exact auxiliary locations mem apart (.inl included)

theorem saved_slot (s : CPU) (slot : Reg × Nat) (included : slot ∈ saveLocations) :
    (savedMemory s).read64 (frame s + BitVec.ofNat 64 slot.2) = s.reg slot.1 := by
  apply read_wordFold _ _ _ _ _ included
  intro a member neq i j
  have proof :
      ∀ x ∈ saveLocations, ∀ y ∈ saveLocations, y ≠ x → ∀ i j : Fin 8,
        BitVec.ofNat 64 x.2 + BitVec.ofNat 64 i.val ≠
        BitVec.ofNat 64 y.2 + BitVec.ofNat 64 j.val := by
    decide +kernel
  exact proof slot included a member neq i j

end Discv5.Reseed.RISCV64
