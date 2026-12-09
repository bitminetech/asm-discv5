import Proofs.Discv5EmitFoundRISCV64CopyRun
import Proofs.Discv5EmitFoundRISCV64LengthStore

namespace Discv5.EmitFound.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement patchWord word_regs)
open Discv5.MsgFinish.RISCV64 (Gpr)

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def idTrace (p : Placement) (s : Machine) (base : Address) : List Discv5.Bucket.RISCV64.Access :=
  [event base 23, event base 24, event base 25 (lengthAddress p s), event base 26, event base 27,
    event base 28, event base 29, event base 30, event base 31]

structure CopyRegisters (p : Placement) (s t : Machine) : Prop where
  cache : t.regs.get? .x9 = some (byteList s)
  size : t.regs.get? .x18 = some (cacheLengthWord p s)
  reserve : t.regs.get? .x19 = some (outputRegion p s).base

private theorem entered_cells {p : Placement} {s v : Machine} {pc ra : Address}
    (cells : stackCells p s v) : stackCells p s (entered v pc ra) := cells

theorem prepare_id_copy {p : Placement} {s t : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (returned : ActionReturned p s t base) (fits : Fits p s) :
    ∃ u, BodyReplay base (link s) t (idTrace p s base) u ∧
      CopyReady p s u base (targetRegion s) (destinationId p s) (idResume base) ∧
      CopyRegisters p s u ∧ stackCells p s u ∧
      u.mem = (patchWord t (p.physical (lengthAddress p s)) (cacheLengthWord p s)).mem := by
  have success := action_invocation_result entry returned
  rw [if_pos fits] at success
  let out := (outputRegion p s).base
  let a := afterBranch base t 24
  have branch := output_branch entry (action_frame entry returned) returned.pc success.1
  dsimp only at branch
  rw [if_neg (nonzero_action_output entry fits)] at branch
  have moved : LiveCursor p s base 24 a := by
    refine ⟨branch.2, read_put _ _ _, ?_, ?_⟩
    unfold a afterBranch
    rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide)]
    exact returned.sp
    change stackCells p s t
    exact action_stack_cells entry returned
  have beginOutput : Gpr.read (prepared base 24 a) .x10 = some out := by
    simp (config := {decide := true}) only [a, afterBranch, prepared, Gpr.read, read_put_other, success.1, out]
  let b := writeAdvance base 24 a .x19 (0#64 + out) (sitePC base 25)
  obtain ⟨move, c25⟩ := moved.sumAt (j := 25) entry .x19 .zero .x10 0 out rfl beginOutput rfl rfl
  have r19 : b.regs.get? .x19 = some (outputRegion p s).base := by
    simp (config := {decide := true}) only [b, writeAdvance, prepared, Gpr.write, read_put_other, read_put, out, BitVec.zero_add]
  have r18 : b.regs.get? .x18 = some (cacheLengthWord p s) := by
    simp (config := {decide := true}) only [b, a, afterBranch, writeAdvance, prepared, Gpr.write, read_put_other, returned.found]
  let c := storedLength p s b base
  obtain ⟨store, c26⟩ := record_length_store entry fits c25 r19 r18
  have outReady : Gpr.read (prepared base 26 c) .x19 = some out := by
    simp (config := {decide := true}) only [c, storedLength, prepared, Gpr.read, read_put_other, word_regs, r19, out]
  let d := writeAdvance base 26 c .x10 (out + (16 : BitVec 12).signExtend 64) (sitePC base 27)
  obtain ⟨addIdOffset, c27⟩ := c26.addAt (j := 27) entry .x10 .x19 out 16 outReady rfl rfl
  let e := writeAdvance base 27 d .x17 4096#64 (sitePC base 28)
  obtain ⟨upper, c28⟩ := c27.upperAt (j := 28) entry .x17 1 rfl rfl
  have high : Gpr.read (prepared base 28 e) .x17 = some 4096#64 := by
    simp (config := {decide := true}) only [e, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
  let f := writeAdvance base 28 e .x17 (4096#64 + (-1832 : BitVec 12).signExtend 64) (sitePC base 29)
  obtain ⟨lo, c29⟩ := c28.addAt (j := 29) entry .x17 .x17 4096 (-1832) high rfl rfl
  have hi : Gpr.read (prepared base 29 f) .x17 = some 2264#64 := by
    simp (config := {decide := true}) only [f, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
  have scratch : Gpr.read (prepared base 29 f) .x26 = some (Discv5.Action.RISCV64.argScratch s) := by
    simp (config := {decide := true}) only [f, e, d, c, b, a, storedLength, afterBranch, prepared, writeAdvance,
      Gpr.read, Gpr.write, read_put_other, word_regs, returned.scratch]
  let g := writeAdvance base 29 f .x11 (targetPointer s) (sitePC base 30)
  obtain ⟨formSource, c30⟩ :=
    c29.sumAt (j := 30) entry .x11 .x26 .x17 _ _ scratch hi rfl rfl
  let h := writeAdvance base 30 g .x12 (0#64 + (32 : BitVec 12).signExtend 64) (sitePC base 31)
  obtain ⟨size, c31⟩ := c30.addAt (j := 31) entry .x12 .zero 0 32 rfl rfl rfl
  let u := entered h (copyPC base) (idResume base)
  obtain ⟨jal, frame, pc, ra⟩ := id_jump entry c31.frame c31.pc
  have firstPart := ((branch.1.append move).append store).append addIdOffset
  have body := (((firstPart.append upper).append lo).append formSource).append size
  have sp : u.regs.get? .x2 = some (stack s).base := by
    unfold u entered
    rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide),
      read_put_other _ _ _ _ (by decide)]
    exact c31.stack
  refine ⟨u, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [idTrace, List.append_assoc, List.singleton_append] using body.append jal
  · refine ⟨frame, pc, sp, ra, ?_, ?_, ?_⟩
    · simp (config := {decide := true}) only [u, h, g, f, e, d, entered, prepared, writeAdvance, Gpr.write,
      read_put_other, read_put, out]
      rfl
    · simp (config := {decide := true}) only [u, h, g, entered, prepared, writeAdvance, Gpr.write,
      read_put_other, read_put]
      rfl
    · simp (config := {decide := true}) only [u, h, entered, prepared, writeAdvance, Gpr.write, read_put_other, read_put]
      rfl
  · refine ⟨?_, ?_, ?_⟩
    · simp (config := {decide := true}) only [u, h, g, f, e, d, c, b, a, entered, prepared, writeAdvance, Gpr.write,
      storedLength, afterBranch, read_put_other, word_regs, returned.target]
    · simp (config := {decide := true}) only [u, h, g, f, e, d, c, entered, prepared, writeAdvance, Gpr.write,
      storedLength, read_put_other, word_regs, r18]
    · simp (config := {decide := true}) only [u, h, g, f, e, d, c, entered, prepared, writeAdvance, Gpr.write,
      storedLength, read_put_other, word_regs, r19]

  · change stackCells p s (entered h (copyPC base) (idResume base))
    exact entered_cells c31.memory
  · rfl

end Discv5.EmitFound.RISCV64
