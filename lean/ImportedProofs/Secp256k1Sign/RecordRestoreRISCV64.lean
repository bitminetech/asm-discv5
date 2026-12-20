import ImportedProofs.Secp256k1Sign.RecordFinishRISCV64
import ImportedProofs.Secp256k1Sign.RecordExitRISCV64

namespace Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address)
set_option maxRecDepth 42000
set_option maxHeartbeats 4000000
attribute [local irreducible] reference

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk : Vector UInt8 32}

open Crypto.RISCV64
variable {s v : CPU}

structure WrapperReturnABI (initial final : CPU) : Prop where
  continuation : final.pc = initial.reg 1
  stack : final.reg 2 = initial.reg 2
  saves : ∀ slot ∈ saveLocations, final.reg slot.1 = initial.reg slot.1
  gp : final.reg 3 = initial.reg 3
  tp : final.reg 4 = initial.reg 4
  s8 : final.reg 24 = initial.reg 24
  s9 : final.reg 25 = initial.reg 25

theorem restored_abi {initial ready final : CPU} (returned : Returned ready final)
    (stack : ready.reg 2 = frameSP initial)
    (slots : ∀ slot ∈ saveLocations,
      ready.mem.read64 (frameSP initial + BitVec.ofNat 64 slot.2) = initial.reg slot.1)
    (even : initial.reg 1 &&& ~~~(1#64) = initial.reg 1)
    (gp : ready.reg 3 = initial.reg 3) (tp : ready.reg 4 = initial.reg 4)
    (s8 : ready.reg 24 = initial.reg 24) (s9 : ready.reg 25 = initial.reg 25) :
    WrapperReturnABI initial final := by
  have savedLink := slots (1, 0) (by decide)
  change ready.mem.read64 (frameSP initial + 0#64) = initial.reg 1 at savedLink
  rw [BitVec.add_zero] at savedLink
  refine ⟨?_, ?_, ?_, returned.gp.trans gp, returned.tp.trans tp, returned.s8.trans s8, returned.s9.trans s9⟩
  · rw [returned.pc, stack, savedLink, even]
  · rw [returned.stack, stack]
    exact BitVec.sub_add_cancel _ _
  · have exits : ∀ slot ∈ saveLocations, final.reg slot.1 =
      ready.mem.read64 (ready.reg 2 + BitVec.ofNat 64 slot.2) := by
      intro slot present
      change slot ∈ ([(1, 0), (8, 8), (9, 16), (18, 24), (19, 32), (20, 40), (21, 48),
        (22, 56), (23, 64), (26, 88), (27, 96)] : List (Reg × Nat)) at present
      simp only [List.mem_cons, List.not_mem_nil, or_false] at present
      rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using returned.ra
      all_goals first | exact returned.s0 | exact returned.s1 | exact returned.s2 | exact returned.s3 |
        exact returned.s4 | exact returned.s5 | exact returned.s6 | exact returned.s7 | exact returned.s10 | exact returned.s11
    intro slot present
    exact (exits slot present).trans (stack.symm ▸ slots slot present)


structure Saved (s v : CPU) : Prop where
  frame : ∀ i < 104, v.mem.cells (frameSP s + BitVec.ofNat 64 i) =
    (openedState s).mem.cells (frameSP s + BitVec.ofNat 64 i)
  gp : v.reg 3 = s.reg 3
  tp : v.reg 4 = s.reg 4
  s8 : v.reg 24 = s.reg 24
  s9 : v.reg 25 = s.reg 25

theorem Saved.slots (h : Saved s v) (slot : Reg × Nat) (member : slot ∈ saveLocations) :
    v.mem.read64 (frameSP s + BitVec.ofNat 64 slot.2) = s.reg slot.1 := by
  have fits : ∀ u ∈ saveLocations, u.2 + 8 ≤ 104 := by decide +kernel
  have size := fits slot member
  rw [← saved_slot s slot member]
  apply Discv5.Reseed.RISCV64.read64_of_bytes
  intro j
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact Crypto.ARM64.Imported.read8_of_cell _ (h.frame _ (by have := j.isLt;omega))

theorem ExitPoint.restore (endpt : ExitPoint l (statePtr s) (workPtr s) x sk s.mem v)
    (even : s.reg 1 &&& ~~~(1#64) = s.reg 1) (kept : Saved s v) :
    WrapperReturnABI s (exitState v) ∧
    EndResult s.mem (exitState v).mem (statePtr s) ((exitState v).reg 10) x sk := by
  have ran := exit_effect v
  have sp : v.reg 2 = frameSP s := by
    have top := endpt.stack
    rw [workPtr] at top
    bv_omega
  refine ⟨restored_abi ran sp kept.slots even kept.gp kept.tp kept.s8 kept.s9,?_⟩
  rw [ran.memory,ran.status];exact endpt.result

end Discv5.RecordBuild.RISCV64
