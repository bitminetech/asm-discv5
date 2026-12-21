import ImportedProofs.Secp256k1Sign.InitReturnRISCV64
import ImportedProofs.Secp256k1Sign.InitForkRISCV64
import ImportedProofs.Discv5ReseedRISCV64.Slots
import ImportedProofs.Discv5ReseedRISCV64.MemoryFrame

namespace Discv5.Init.RISCV64

set_option maxRecDepth 42000
set_option maxHeartbeats 4500000

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (wordFold read_wordFold store_outside)
open Crypto.ARM64.Imported (address_reconstruct)

def saveLocations : List (Reg × Nat) :=
  savedRegs.map fun (reg, i) => (reg, i * 8)

theorem saved_slot (s : CPU) (slot : Reg × Nat) (included : slot ∈ saveLocations) :
    (openedState s).mem.read64 (frameSP s + BitVec.ofNat 64 slot.2) = s.reg slot.1 := by
  rw [(open_frame s).memory]
  change (saveLocations.foldl (wordFold (frameSP s) s.reg) s.mem).read64
    (frameSP s + BitVec.ofNat 64 slot.2) = s.reg slot.1
  apply read_wordFold _ _ _ _ _ included
  have pairwise : ∀ x ∈ saveLocations, ∀ y ∈ saveLocations, y ≠ x → ∀ i j : Fin 8,
      BitVec.ofNat 64 x.2 + BitVec.ofNat 64 i.val ≠
      BitVec.ofNat 64 y.2 + BitVec.ofNat 64 j.val := by decide +kernel
  exact pairwise slot included

variable {s v : CPU}

structure WrapperReturnABI (initial final : CPU) : Prop where
  continuation : final.pc = initial.reg 1
  stack : final.reg 2 = initial.reg 2
  saves : ∀ slot ∈ saveLocations, final.reg slot.1 = initial.reg slot.1
  gp : final.reg 3 = initial.reg 3
  tp : final.reg 4 = initial.reg 4

theorem restored_abi {initial ready final : CPU} (returned : Returned ready final)
    (stack : ready.reg 2 = frameSP initial)
    (slots : ∀ slot ∈ saveLocations,
      ready.mem.read64 (frameSP initial + BitVec.ofNat 64 slot.2) = initial.reg slot.1)
    (even : initial.reg 1 &&& ~~~(1#64) = initial.reg 1)
    (gp : ready.reg 3 = initial.reg 3) (tp : ready.reg 4 = initial.reg 4) :
    WrapperReturnABI initial final := by
  have savedLink := slots (1, 0) (by decide)
  change ready.mem.read64 (frameSP initial + 0#64) = initial.reg 1 at savedLink
  rw [BitVec.add_zero] at savedLink
  refine ⟨?_, ?_, ?_, returned.gp.trans gp, returned.tp.trans tp⟩
  · rw [returned.pc, stack, savedLink, even]
  · rw [returned.stack, stack]
    exact BitVec.sub_add_cancel _ _
  · have exits : ∀ slot ∈ saveLocations, final.reg slot.1 =
      ready.mem.read64 (ready.reg 2 + BitVec.ofNat 64 slot.2) := by
      intro slot present
      change slot ∈ ([(1, 0), (8, 8), (9, 16), (18, 24), (19, 32), (20, 40), (21, 48),
        (22, 56), (23, 64), (24, 72), (25, 80), (26, 88), (27, 96)] : List (Reg × Nat)) at present
      simp only [List.mem_cons, List.not_mem_nil, or_false] at present
      rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using returned.ra
      all_goals first | exact returned.s0 | exact returned.s1 | exact returned.s2 | exact returned.s3 |
        exact returned.s4 | exact returned.s5 | exact returned.s6 | exact returned.s7 | exact returned.s8 | exact returned.s9 |
        exact returned.s10 | exact returned.s11
    intro slot present
    exact (exits slot present).trans (stack.symm ▸ slots slot present)


structure StackSaved (s v : CPU) : Prop where
  frame : ∀ i < 104, v.mem.read8 (frameSP s + BitVec.ofNat 64 i) =
    (openedState s).mem.read8 (frameSP s + BitVec.ofNat 64 i)
  gp : v.reg 3 = s.reg 3
  tp : v.reg 4 = s.reg 4

theorem StackSaved.slots (h : StackSaved s v) (slot : Reg × Nat) (member : slot ∈ saveLocations) :
    v.mem.read64 (frameSP s + BitVec.ofNat 64 slot.2) = s.reg slot.1 := by
  have fits : ∀ u ∈ saveLocations, u.2 + 8 ≤ 104 := by decide +kernel
  have size := fits slot member
  rw [← saved_slot s slot member]
  apply Discv5.Reseed.RISCV64.read64_of_bytes
  intro j
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact h.frame _ (by have := j.isLt;omega)

theorem finish_frame {rc : Addr} (h : StackSaved s v) (closing : Closing (frame s) v rc)
    (even : s.reg 1 &&& ~~~(1#64) = s.reg 1) :
    WrapperReturnABI s (exitState v) ∧ (exitState v).mem = v.mem ∧ (exitState v).reg 10 = rc :=
  ⟨restored_abi (exit_effect v) closing.stack h.slots even h.gp h.tp,(exit_effect v).memory,(exit_effect v).status.trans closing.status⟩

end Discv5.Init.RISCV64
