import Proofs.Discv5SendPacketRISCV64CopyRun
import Proofs.Discv5SendPacketRISCV64LengthStore

namespace Discv5.SendPacket.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)

set_option maxRecDepth 6000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

def endpointTrace (base : Address) : List Discv5.Bucket.RISCV64.Access :=
  [event base 24, event base 25, event base 26, event base 27, event base 28, event base 29]

structure CopyRegisters (p : Placement) (s t : Machine) : Prop where
  cache : t.regs.get? .x18 = some (byteList s)
  size : t.regs.get? .x19 = some (cacheLengthWord p s)
  reserve : t.regs.get? .x20 = some (outputRegion p s).base

private theorem put_mem (s : Machine) (r : Register) (v : RegisterType r) :
    (put s r v).mem = s.mem := rfl

theorem prepare_endpoint_copy {p : Placement} {s t : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (returned : ActionReturned p s t base) (fits : Fits p s) :
    ∃ u, BodyReplay base (link s) t (endpointTrace base) u ∧
      CopyReady p s u base (targetRegion s) (destinationEndpoint p s) (endpointResume base) ∧
      CopyRegisters p s u ∧ stackCells p s u ∧ u.mem = t.mem := by
  have success := action_invocation_result entry returned
  rw [if_pos fits] at success
  let out := (outputRegion p s).base
  let a := afterBranch base t 25
  have branch := output_branch entry (action_frame entry returned) returned.pc success.1
  dsimp only at branch
  rw [if_neg (nonzero_action_output entry fits)] at branch
  have moved : LiveCursor p s base 25 a := by
    refine ⟨branch.2, read_put _ _ _, ?_, ?_⟩
    · unfold a afterBranch
      rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide)]
      exact returned.sp
    · intro address owns
      exact action_stack_cells entry returned address owns
  have beginOutput : Gpr.read (prepared base 25 a) .x10 = some out := by
    simp (config := {decide := true}) only [a, afterBranch, prepared, Gpr.read, read_put_other, success.1, out]
  let b := writeAdvance base 25 a .x20 (0#64 + out) (sitePC base 26)
  obtain ⟨movedOut, c26⟩ := moved.sumAt (j := 26) entry .x20 .zero .x10 0 out rfl beginOutput rfl rfl
  have outReady : Gpr.read (prepared base 26 b) .x20 = some out := by
    simp (config := {decide := true}) only [b, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put, BitVec.zero_add]
  let c := writeAdvance base 26 b .x10 (out + (16 : BitVec 12).signExtend 64) (sitePC base 27)
  obtain ⟨destination, c27⟩ := c26.addAt (j := 27) entry .x10 .x20 out 16 outReady rfl rfl
  have srcReady : Gpr.read (prepared base 27 c) .x9 = some (targetPointer s) := by
    simp (config := {decide := true}) only [a, b, c, afterBranch, prepared, writeAdvance, Gpr.read,
      Gpr.write, read_put_other, returned.target]
  let d := writeAdvance base 27 c .x11 (0#64 + targetPointer s) (sitePC base 28)
  obtain ⟨source, c28⟩ := c27.sumAt (j := 28) entry .x11 .zero .x9 0 _ rfl srcReady rfl rfl
  let e := writeAdvance base 28 d .x12 (0#64 + (32 : BitVec 12).signExtend 64) (sitePC base 29)
  obtain ⟨size, c29⟩ := c28.addAt (j := 29) entry .x12 .zero 0 32 rfl rfl rfl
  let u := entered e (copyPC base) (endpointResume base)
  obtain ⟨jal, frame, pc, ra⟩ := endpoint_jump entry c29.frame c29.pc
  have sp : u.regs.get? .x2 = some (stack s).base := by
    have before : e.regs.get? .x2 = some (stack s).base := c29.stack
    unfold u entered
    simpa (config := {decide := true}) only [read_put_other] using before
  refine ⟨u, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [endpointTrace, List.append_assoc, List.singleton_append] using
      (((((branch.1.append movedOut).append destination).append source).append size).append jal)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact frame
    · exact pc
    · exact sp
    · exact ra
    · simp (config := {decide := true}) only [u, e, d, c, entered, prepared, writeAdvance, Gpr.write,
        read_put_other, read_put, out]
      rfl
    · simp (config := {decide := true}) only [u, e, d, entered, prepared, writeAdvance, Gpr.write,
        read_put_other, read_put, BitVec.zero_add]
      rfl
    · simp (config := {decide := true}) only [u, e, entered, prepared, writeAdvance, Gpr.write, read_put_other, read_put]
      rfl
  · refine ⟨?_, ?_, ?_⟩
    · simp (config := {decide := true}) only [u, e, d, c, b, a, entered, prepared, writeAdvance,
        Gpr.write, afterBranch, read_put_other, returned.found]
    · simp (config := {decide := true}) only [u, e, d, c, b, a, entered, prepared, writeAdvance,
        Gpr.write, afterBranch, read_put_other, returned.scratch]
    · simp (config := {decide := true}) only [u, e, d, c, b, a, entered, prepared, writeAdvance,
        Gpr.write, afterBranch, read_put_other, read_put, BitVec.zero_add, out]
  · intro address owns
    change u.mem[(p.physical address).toNat]? = _
    rw [show u.mem = e.mem by simp only [u, entered, put_mem]]
    exact c29.memory address owns
  · simp only [u, e, d, c, b, a, entered, writeAdvance, prepared, Gpr.write, afterBranch, put_mem]

end Discv5.SendPacket.RISCV64
