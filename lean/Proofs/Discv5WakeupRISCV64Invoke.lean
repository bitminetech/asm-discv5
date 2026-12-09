import Proofs.Discv5WakeupRISCV64Compute

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)

set_option maxRecDepth 14500
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem invoke_action {p : Placement} {initial s : Machine} {base : Address}
    (entry : FrameEntry p initial base) (cursor : Cursor p initial base 30 s)
    (scratchAddr deadline : Address) (haveScratch : Gpr.read s .s10 = some scratchAddr)
    (haveDeadline : Gpr.read s .s0 = some deadline)
    (aligned : Sail.BitVec.access (target base) 0 = 0#1) :
    ∃ t, Replay base (link initial) s [event base 30, event base 31, event base 32, event base 33] t ∧
      Frame p initial t ∧ Gpr.read t .a0 = some scratchAddr ∧ Gpr.read t .a1 = some 6#64 ∧
      Gpr.read t .a2 = some 24#64 ∧ Gpr.read t .s0 = some deadline ∧ Gpr.read t .s10 = some scratchAddr ∧
      Gpr.read t .sp = Gpr.read s .sp ∧ t.regs.get? .PC = some (target base) ∧ t.regs.get? .x1 = some (resume base) ∧ t.mem = s.mem ∧ Gpr.read t .s1 = Gpr.read s .s1 := by
  obtain ⟨first, at31⟩ := cursor.moveAt (j:=31) entry .a0 .s10 scratchAddr
    ((Gpr.read_prepared _ _ _ _).trans haveScratch) rfl rfl
  let a := writeAdvance base 30 s .a0 scratchAddr (sitePC base 31)
  obtain ⟨second, at32⟩ := at31.addAt (j:=32) entry .a1 .zero 0 6 rfl rfl rfl
  let b := writeAdvance base 31 a .a1 6#64 (sitePC base 32)
  obtain ⟨third, at33⟩ := at32.addAt (j:=33) entry .a2 .zero 0 24 rfl rfl rfl
  let c := writeAdvance base 32 b .a2 24#64 (sitePC base 33)
  obtain ⟨fourth, frame⟩ := call_action entry at33 aligned
  let t := called base c
  have stable (reg : Gpr) (notLink : reg ≠ .ra) : Gpr.read t reg = Gpr.read c reg := by
    cases reg <;> simp_all (config := {decide := true}) [t, called, Gpr.read, read_put_other, read_put]
  refine ⟨t, first.append (second.append (third.append fourth)), frame, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [stable _ (by decide)]
    unfold c b a
    rw [Gpr.read_other _ _ _ _ _ _ _ (by decide), Gpr.read_other _ _ _ _ _ _ _ (by decide)]
    exact Gpr.read_result _ _ _ _ _ _ (by decide)
  · rw [stable _ (by decide)]
    unfold c b
    rw [Gpr.read_other _ _ _ _ _ _ _ (by decide)]
    exact Gpr.read_result _ _ _ _ _ _ (by decide)
  · rw [stable _ (by decide)]
    exact Gpr.read_result _ _ _ _ _ _ (by decide)
  · rw [stable _ (by decide)]
    unfold c b a
    rw [Gpr.read_other _ _ _ _ _ _ _ (by decide), Gpr.read_other _ _ _ _ _ _ _ (by decide),
      Gpr.read_other _ _ _ _ _ _ _ (by decide)]
    exact haveDeadline
  · rw [stable _ (by decide)]
    unfold c b a
    rw [Gpr.read_other _ _ _ _ _ _ _ (by decide), Gpr.read_other _ _ _ _ _ _ _ (by decide),
      Gpr.read_other _ _ _ _ _ _ _ (by decide)]
    exact haveScratch
  · rw [stable _ (by decide)]
    unfold c b a
    rw [Gpr.read_other _ _ _ _ _ _ _ (by decide), Gpr.read_other _ _ _ _ _ _ _ (by decide),
      Gpr.read_other _ _ _ _ _ _ _ (by decide)]
  · exact read_put _ _ _
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · simp [t, called, put, c, b, a, advance_mem]
  · rw [stable _ (by decide)]
    unfold c b a
    rw [Gpr.read_other _ _ _ _ _ _ _ (by decide), Gpr.read_other _ _ _ _ _ _ _ (by decide),
      Gpr.read_other _ _ _ _ _ _ _ (by decide)]

end Discv5.Wakeup.RISCV64
