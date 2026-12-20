import ImportedProofs.Secp256k1Sign.ReturnRISCV64
import ImportedProofs.Discv5ReseedRISCV64.MemoryFrame

namespace Discv5.IDSign.RISCV64
open Crypto.Secp256k1.Sign.RISCV64
open Crypto.Baseline (BorrowScope)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (wordFold read_wordFold)

def saveLocations : List (Reg × Nat) :=
  savedRegs.map fun (reg, i) => (reg, i * 8)

theorem saved_slot (s : CPU) (slot : Reg × Nat) (included : slot ∈ saveLocations) :
    (entryState s).mem.read64 (frameSP s + BitVec.ofNat 64 slot.2) = s.reg slot.1 := by
  rw [(entry_effect s).memory]
  change (saveLocations.foldl (wordFold (frameSP s) s.reg) s.mem).read64
    (frameSP s + BitVec.ofNat 64 slot.2) = s.reg slot.1
  apply read_wordFold _ _ _ _ _ included
  have pairwise : ∀ x ∈ saveLocations, ∀ y ∈ saveLocations, y ≠ x → ∀ i j : Fin 8,
      BitVec.ofNat 64 x.2 + BitVec.ofNat 64 i.val ≠
      BitVec.ofNat 64 y.2 + BitVec.ofNat 64 j.val := by decide +kernel
  exact pairwise slot included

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
        (22, 56), (23, 64), (26, 88), (27, 96)] : List (Reg × Nat)) at present
      simp only [List.mem_cons, List.not_mem_nil, or_false] at present
      rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using returned.ra
      all_goals first | exact returned.s0 | exact returned.s1 | exact returned.s2 | exact returned.s3 |
        exact returned.s4 | exact returned.s5 | exact returned.s6 | exact returned.s7 | exact returned.s10 | exact returned.s11
    intro slot present
    exact (exits slot present).trans (stack.symm ▸ slots slot present)

theorem returned_saved_slots {initial endpoint : CPU}
    (preserved : ∀ i < 104,
      endpoint.mem.read8 (frameSP initial + BitVec.ofNat 64 i) =
        (entryState initial).mem.read8 (frameSP initial + BitVec.ofNat 64 i)) :
    ∀ slot ∈ saveLocations,
      endpoint.mem.read64 (frameSP initial + BitVec.ofNat 64 slot.2) = initial.reg slot.1 := by
  intro slot member
  have fits : ∀ u ∈ saveLocations, u.2 + 8 ≤ 104 := by decide +kernel
  have size := fits slot member
  have byte (i : Fin 8) :
      endpoint.mem.read8 (frameSP initial + BitVec.ofNat 64 slot.2 + BitVec.ofNat 64 i.val) =
        (entryState initial).mem.read8 (frameSP initial + BitVec.ofNat 64 slot.2 + BitVec.ofNat 64 i.val) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact preserved (slot.2 + i.val) (by have := i.isLt; omega)
  rw [← saved_slot initial slot member]
  unfold Arm64.Memory.read64
  rw [byte ⟨0, by decide⟩, byte ⟨1, by decide⟩, byte ⟨2, by decide⟩, byte ⟨3, by decide⟩,
    byte ⟨4, by decide⟩, byte ⟨5, by decide⟩, byte ⟨6, by decide⟩, byte ⟨7, by decide⟩]

theorem restored_abi_from_frame {initial ready final : CPU} (returned : Returned ready final)
    (stack : ready.reg 2 = frameSP initial)
    (frame : ∀ i < 104, ready.mem.read8 (frameSP initial + BitVec.ofNat 64 i) =
      (entryState initial).mem.read8 (frameSP initial + BitVec.ofNat 64 i))
    (even : initial.reg 1 &&& ~~~(1#64) = initial.reg 1)
    (gp : ready.reg 3 = initial.reg 3) (tp : ready.reg 4 = initial.reg 4) :
    WrapperReturnABI initial final :=
  restored_abi returned stack (returned_saved_slots frame) even gp tp


theorem Scheduled.frame {base} {c : Nested base} {scope : BorrowScope}
    {env : MemorySchedule scope.protected} {tick events} {initial out : CPU}
    (run : Scheduled c env tick events out)
    (stack : c.cpu.reg 2 = frameSP initial)
    (even : initial.reg 1 &&& ~~~(1#64) = initial.reg 1)
    (same : ∀ r ∈ ([3,4,24,25] : List Reg), c.cpu.reg r = initial.reg r)
    (kept : ∀ i < 104, c.cpu.mem.read8 (frameSP initial + BitVec.ofNat 64 i) =
      (entryState initial).mem.read8 (frameSP initial + BitVec.ofNat 64 i))
    (visible : ∀ i < 104, let p := frameSP initial + BitVec.ofNat 64 i
                          scope.protected p ∧ ¬ (borrowScope base c.cpu).exclusive p) :
    let final := exitState (translate out)
    WrapperReturnABI initial final ∧ final.reg 24 = initial.reg 24 ∧ final.reg 25 = initial.reg 25 := by
  obtain ⟨_,_,_,_,post,stable,_⟩ := run
  have regs (r : Reg) (ok : r ∈ ([3,4,24,25] : List Reg)) :
      (translate out).reg r = initial.reg r := by
    apply Eq.trans _ (same r ok)
    have eq : (translate out).reg r = out.reg r := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ok
      rcases ok with rfl|rfl|rfl|rfl <;>
        unfold translate <;> split <;>
        simp (config := {decide := true}) [invalid,skipInvalid,loadFour,Instruction.step,CPU.advance,CPU.reg,CPU.put] <;>
        split <;> simp (config := {decide := true})
    apply eq.trans
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl|rfl|rfl|rfl
    · exact post.platform _ (.inl rfl)
    · exact post.platform _ (.inr rfl)
    · exact post.saved 9
    · exact post.saved 10
  have e := exit_effect (translate out)
  refine ⟨restored_abi_from_frame e ?_ ?_ even (regs 3 (by decide)) (regs 4 (by decide)),
    e.s8.trans (regs 24 (by decide)),e.s9.trans (regs 25 (by decide))⟩
  · exact (status_effect out).2.2.2.trans (post.stack.trans stack)
  · intro i hi
    have v := visible i hi
    rw [(status_effect out).2.2.1]
    exact (Crypto.ARM64.Imported.read8_of_cell _ (stable _ v.1 v.2)).trans (kept i hi)

end Discv5.IDSign.RISCV64
