import Proofs.Discv5DeriveKeysRISCV64Tail
import Proofs.Discv5DeriveKeysPreserve
import ImportedProofs.Discv5ReseedRISCV64.MemoryFrame

namespace Discv5.DeriveKeys.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (wordFold read_wordFold store_outside)
open Crypto.ARM64.Imported (address_reconstruct)

def saveLocations : List (Reg × Nat) :=
  savedRegs.zipIdx.map fun (reg, i) => (reg, i * 8)

theorem saved_slot (s : CPU) (slot : Reg × Nat) (included : slot ∈ saveLocations) :
    (saveFrame s).read64 (frameSP s + BitVec.ofNat 64 slot.2) = s.reg slot.1 := by
  change (saveLocations.foldl (wordFold (frameSP s) s.reg) s.mem).read64
    (frameSP s + BitVec.ofNat 64 slot.2) = s.reg slot.1
  apply read_wordFold _ _ _ _ _ included
  have pairwise : ∀ x ∈ saveLocations, ∀ y ∈ saveLocations, y ≠ x → ∀ i j : Fin 8,
      BitVec.ofNat 64 x.2 + BitVec.ofNat 64 i.val ≠
      BitVec.ofNat 64 y.2 + BitVec.ofNat 64 j.val := by decide +kernel
  exact pairwise slot included

set_option maxHeartbeats 1200000 in
theorem saved_frame_keeps (s : CPU) (a : Addr)
    (outside : ∀ i < 104, a ≠ frameSP s + BitVec.ofNat 64 i) :
    (saveFrame s).cells a = s.mem.cells a := by
  have foldKept (locations : List (Reg × Nat)) (m : Memory)
      (fits : ∀ slot ∈ locations, slot.2 + 8 ≤ 104) :
      (locations.foldl (wordFold (frameSP s) s.reg) m).cells a = m.cells a := by
    induction locations generalizing m with
    | nil => rfl
    | cons slot rest ih =>
      rw [List.foldl_cons, ih _ (fun q member => fits q (List.mem_cons_of_mem _ member))]
      have separated : 8 ≤ (a - (frameSP s + BitVec.ofNat 64 slot.2)).toNat := by
        by_contra close
        let i := (a - (frameSP s + BitVec.ofNat 64 slot.2)).toNat
        have limit : i < 8 := Nat.lt_of_not_ge close
        have slotFit := fits slot List.mem_cons_self
        have address : a = frameSP s + BitVec.ofNat 64 (slot.2 + i) := by
          rw [BitVec.ofNat_add, ← BitVec.add_assoc]
          exact (address_reconstruct (frameSP s + BitVec.ofNat 64 slot.2) a).symm
        exact outside (slot.2 + i) (by omega) address
      exact store_outside .double m _ a (s.reg slot.1) separated
  have fits : ∀ slot ∈ saveLocations, slot.2 + 8 ≤ 104 := by decide +kernel
  change (saveLocations.foldl (wordFold (frameSP s) s.reg) s.mem).cells a = _
  exact foldKept saveLocations s.mem fits

def Saved (s : CPU) (m : Memory) : Prop :=
  ∀ slot ∈ saveLocations, m.read64 (frameSP s + BitVec.ofNat 64 slot.2) = s.reg slot.1

theorem Saved.keep {s : CPU} {m n : Memory} (saved : Saved s m)
    (same : Retains m n (frameSP s) 0 104) : Saved s n := by
  intro slot included
  have fit : ∀ x ∈ saveLocations, x.2 + 8 ≤ 104 := by decide +kernel
  exact (same.word slot.2 (by omega) (fit _ included)).trans (saved _ included)

theorem entered_saved (s : CPU) : Saved s (preparedMemory s) := by
  have initial : Saved s (saveFrame s) := saved_slot s
  apply initial.keep
  have update : preparedMemory s = putHeader (saveFrame s) (frameSP s + 112#64) 64 33 := by
    simp [preparedMemory, Width.store, putHeader, BitVec.add_assoc]
  rw [update]
  apply Retains.ofOutside (by decide)
  intro a _ fit
  apply putHeader_outside
  bv_omega

theorem entered_unchanged (s : CPU) (a : Addr)
    (away : 864 ≤ (a - frameSP s).toNat) : (preparedMemory s).cells a = s.mem.cells a := by
  have update : preparedMemory s = putHeader (saveFrame s) (frameSP s + 112#64) 64 33 := by
    simp [preparedMemory, Width.store, putHeader, BitVec.add_assoc]
  rw [update, putHeader_outside _ _ _ _ _ (by bv_omega)]
  apply saved_frame_keeps
  intro i fit eq
  rw [eq, show frameSP s + BitVec.ofNat 64 i - frameSP s = BitVec.ofNat 64 i by bv_omega,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at away
  omega

set_option maxHeartbeats 2000000 in
theorem restore_abi {s body : CPU} (frame : body.reg 2 = frameSP s)
    (saved : Saved s body.mem) (link : s.reg 1 &&& ~~~(1#64) = s.reg 1)
    (gp : body.reg 3 = s.reg 3) (tp : body.reg 4 = s.reg 4) :
    let t := exitState body
    t.pc = s.reg 1 ∧ t.reg 2 = s.reg 2 ∧ (∀ r ∈ savedRegs, t.reg r = s.reg r) ∧
      t.reg 3 = s.reg 3 ∧ t.reg 4 = s.reg 4 ∧ t.reg 10 = body.reg 10 ∧ t.mem = body.mem := by
  have h := exit_effect body
  have ra : body.mem.read64 (body.reg 2) = s.reg 1 := by
    rw [frame]
    simpa using saved (1, 0) (by decide +kernel)
  refine ⟨?_, ?_, ?_, h.gp.trans gp, h.tp.trans tp, h.status, h.memory⟩
  · rw [h.pc, ra, link]
  · rw [h.stack, frame, frameSP]
    bv_omega
  · intro r member
    simp only [savedRegs, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h.ra.trans ra
    · rw [h.s0, frame]
      exact saved (8, 8) (by decide +kernel)
    · rw [h.s1, frame]
      exact saved (9, 16) (by decide +kernel)
    · rw [h.s2, frame]
      exact saved (18, 24) (by decide +kernel)
    · rw [h.s3, frame]
      exact saved (19, 32) (by decide +kernel)
    · rw [h.s4, frame]
      exact saved (20, 40) (by decide +kernel)
    · rw [h.s5, frame]
      exact saved (21, 48) (by decide +kernel)
    · rw [h.s6, frame]
      exact saved (22, 56) (by decide +kernel)
    · rw [h.s7, frame]
      exact saved (23, 64) (by decide +kernel)
    · rw [h.s8, frame]
      exact saved (24, 72) (by decide +kernel)
    · rw [h.s9, frame]
      exact saved (25, 80) (by decide +kernel)
    · rw [h.s10, frame]
      exact saved (26, 88) (by decide +kernel)
    · rw [h.s11, frame]
      exact saved (27, 96) (by decide +kernel)

end Discv5.DeriveKeys.RISCV64
