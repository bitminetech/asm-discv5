import Proofs.Discv5IDVerifyRISCV64VerifiedTail
import Proofs.Discv5IDVerifyRISCV64SavedMemory

namespace Discv5.IDVerify.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort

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
        exact returned.s4 | exact returned.s5 | exact returned.s6 | exact returned.s7 | exact returned.s8 |
        exact returned.s9 | exact returned.s10 | exact returned.s11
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

open Discv5.Imported.Secp256k1Verify.RISCV64 (stack destination UserResult)

theorem saved_memory_through_verifier {initial hashed child final : CPU} {observed : Addr → Prop}
    (childSP : child.reg 2 = frameSP initial)
    (low : 1936 ≤ (frameSP initial).toNat)
    (high : (frameSP initial).toNat + 104 ≤ 2^64)
    (visible : ∀ i < 104, observed (frameSP initial + BitVec.ofNat 64 i))
    (outApart : ∀ i < 104, ¬(destination child).Contains (frameSP initial + BitVec.ofNat 64 i))
    (hashedFrame : ∀ i < 104, hashed.mem.read8 (frameSP initial + BitVec.ofNat 64 i) =
      (entryState initial).mem.read8 (frameSP initial + BitVec.ofNat 64 i))
    (verifierFrame : ∀ a, observed a → ¬(stack child).Contains a → ¬(destination child).Contains a →
      final.mem.read8 a = hashed.mem.read8 a) :
    ∀ i < 104, final.mem.read8 (frameSP initial + BitVec.ofNat 64 i) =
      (entryState initial).mem.read8 (frameSP initial + BitVec.ofNat 64 i) := by
  intro i fit
  have saveAddress : (frameSP initial + BitVec.ofNat 64 i).toNat = (frameSP initial).toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega : (frameSP initial).toNat + i < 2^64)]
  have stackAddress : (child.reg 2 - 1936#64).toNat = (frameSP initial).toNat - 1936 := by
    rw [childSP]
    bv_omega
  have offStack : ¬(stack child).Contains (frameSP initial + BitVec.ofNat 64 i) := by
    change ¬((child.reg 2 - 1936#64).toNat ≤ (frameSP initial + BitVec.ofNat 64 i).toNat ∧
      (frameSP initial + BitVec.ofNat 64 i).toNat < (child.reg 2 - 1936#64).toNat + 1936)
    rw [stackAddress, saveAddress]
    omega
  exact (verifierFrame _ (visible i fit) offStack (outApart i fit)).trans (hashedFrame i fit)

theorem restored_abi_after_verifier {initial child returned : CPU}
    (verified : UserResult child returned)
    (childSP : child.reg 2 = frameSP initial)
    (childGP : child.reg 3 = initial.reg 3)
    (childTP : child.reg 4 = initial.reg 4)
    (even : initial.reg 1 &&& ~~~(1#64) = initial.reg 1)
    (frame : ∀ i < 104, (exitState (statusExit returned)).mem.read8 (frameSP initial + BitVec.ofNat 64 i) =
      (entryState initial).mem.read8 (frameSP initial + BitVec.ofNat 64 i)) :
    WrapperReturnABI initial (exitState (statusExit returned)) := by
  have restored := exit_effect (statusExit returned)
  have untouched (r : Reg) (notStatus : r ≠ 10) : (statusExit returned).reg r = returned.reg r := by
    rw [status_effect]
    have notStatusNat : r.toNat ≠ 10 := fun eq => notStatus (BitVec.eq_of_toNat_eq eq)
    have reverse : (10 : Reg).toNat ≠ r.toNat := Ne.symm notStatusNat
    simp only [CPU.put, CPU.advance, CPU.reg, reverse, ↓reduceIte, Vector.getElem_set]
  apply restored_abi_from_frame restored
  · exact (untouched 2 (by decide)).trans (verified.result.sp.trans childSP)
  · rw [restored.memory] at frame
    exact frame
  · exact even
  · exact (untouched 3 (by decide)).trans (verified.gp.trans childGP)
  · exact (untouched 4 (by decide)).trans (verified.tp.trans childTP)


end Discv5.IDVerify.RISCV64
