import Proofs.Discv5RequestMessageRISCV64FinishEntry
import Proofs.Discv5RequestMessageRISCV64Control

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement savedGpr view)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

private theorem copy_input_mem (mapping : Copy.RISCV64.Placement) {a b : Machine} (same : a.mem = b.mem)
    (size : Nat) (source : Address) :
    Copy.RISCV64.inputBytes mapping a size source = Copy.RISCV64.inputBytes mapping b size source := by
  induction size generalizing source with
  | zero => rfl
  | succ n ih =>
    simp only [Copy.RISCV64.inputBytes, ih, Copy.RISCV64.virtualMemory, same]

structure FinishObservation (initial child : Machine) (base : Address) (size : Nat) : Prop where
  stack : MsgFinish.RISCV64.stackPointer child = (stack initial).base
  scratch : MsgFinish.RISCV64.scratch child = scratch initial
  continuation : link child = base + 152#64
  length : MsgFinish.RISCV64.length child = BitVec.ofNat 64 size

theorem invoke_finish {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 54 s)
    (checked : Equal MsgFinish.RISCV64.requirements)
    (scratchReg : s.regs.get? .x26 = some (scratch initial))
    (kind : Address) (kindReg : s.regs.get? .x11 = some kind)
    (size : Nat) (small : size ≤ 37)
    (endReg : s.regs.get? .x12 = some (source initial + BitVec.ofNat 64 size)) :
    ∃ child after final trace,
      CallerReplay base (link initial) s [event base 54, callEvent base 55] child ∧
      MsgFinish.RISCV64.Completed (finishTarget base) child after trace ∧ trace.length ≤ 9200 ∧
      CallerReplay base (link initial) after (exitTrace initial base) final ∧
      Frame p initial final ∧ final.regs.get? .PC = some (link initial) ∧
      final.regs.get? .x2 = initial.regs.get? .x2 ∧ (∀ i < 13, savedGpr final i = savedGpr initial i) ∧
      Copy.RISCV64.inputBytes (MsgFinish.RISCV64.layout p) final (MsgFinish.RISCV64.output child).size
        (destination initial) =
        MsgFinish.reference kind (Copy.RISCV64.inputBytes (MsgFinish.RISCV64.layout p) s size (source initial)) ∧
      MsgFinish.RISCV64.Entry p child (finishTarget base) ∧ FinishObservation initial child base size := by
  let t54 := writeAdvance base 54 s .x10 (0#64 + scratch initial) (sitePC base 55)
  have readyData : Gpr.read (prepared base 54 s) .x26 = some (scratch initial) :=
    (read_put_other s .nextPC .x26 _ (by decide)).trans scratchReg
  obtain ⟨r54, c54⟩ := cursor.sumAt (j := 55) entry .x10 .zero .x26 0 (scratch initial) rfl readyData rfl rfl
  let child := childState base 55 t54 (finishTarget base) (base + 152#64)
  have targetAligned : Sail.BitVec.access (finishTarget base) 0 = 0#1 := by
    apply halfword_aligned_of_toNat
    unfold finishTarget
    rw [BitVec.toNat_sub_of_le (by change 1280 ≤ base.toNat; have := entry.calleesBelow; omega)]
    change (base.toNat - 1280) % 2 = 0
    have := entry.alignment
    have := entry.calleesBelow
    omega
  have path := direct_call entry c54.frame c54.pc (-1428) (i := 55)
    rfl (finish_call_target base) (resume := base + 152#64)
    (by change base + 148#64 + 4#64 = base + 152#64; rw [BitVec.add_assoc]; rfl) targetAligned
  have frame : Frame p initial child := child_frame c54.frame
  have a0 : child.regs.get? .x10 = some (scratch initial) := by
    simp (config := {decide := true}) only [child, childState, t54, prepared, writeAdvance, Gpr.write,
      read_put_other, read_put]
    exact congrArg some (BitVec.zero_add _)
  have a1 : child.regs.get? .x11 = some kind := by
    simp (config := {decide := true}) only [child, childState, t54, prepared, writeAdvance, Gpr.write, read_put_other, kindReg]
  have a2 : child.regs.get? .x12 = some (source initial + BitVec.ofNat 64 size) := by
    simp (config := {decide := true}) only [child, childState, t54, prepared, writeAdvance, Gpr.write, read_put_other, endReg]
  have sp : child.regs.get? .x2 = some (stack initial).base := by
    simp (config := {decide := true}) only [child, childState, t54, prepared, writeAdvance, Gpr.write, read_put_other, cursor.stack]
  have ra : child.regs.get? .x1 = some (base + 152#64) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have raEq : link child = base + 152#64 := by
    change (child.regs.get? .x1).getD 0 = _
    rw [ra]
    rfl
  have scratchSame : MsgFinish.RISCV64.scratch child = scratch initial := by
    change (child.regs.get? .x10).getD 0 = _
    rw [a0]
    rfl
  have src : MsgFinish.RISCV64.source child = source initial :=
    congrArg (fun a => a + BitVec.ofNat 64 MsgFinish.payloadOffset) scratchSame
  have dst : MsgFinish.RISCV64.destination child = destination initial :=
    congrArg (fun a => a + BitVec.ofNat 64 MsgFinish.messageOffset) scratchSame
  have typeEq : MsgFinish.RISCV64.kind child = kind := by
    change (child.regs.get? .x11).getD 0 = _
    rw [a1]
    rfl
  have sizeEq : MsgFinish.RISCV64.length child = BitVec.ofNat 64 size := by
    change (child.regs.get? .x12).getD 0 - MsgFinish.RISCV64.source child = _
    rw [a2, Option.getD_some, src, BitVec.add_comm (source initial)]
    exact BitVec.add_sub_cancel _ _
  have sizeNat : (MsgFinish.RISCV64.length child).toNat = size := by
    rw [sizeEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have childSaved : ∀ i < 13, ∃ value, savedGpr child i = some value :=
    fun i fits => frame.saved i fits (entry.saved i fits)
  have entered := finish_entry entry frame (read_put _ _ _) sp a0 (typeEq.symm ▸ a1)
    (sizeEq.symm ▸ a2) (sizeNat.symm ▸ small) (raEq.symm ▸ ra) raEq childSaved
  have childStack : MsgFinish.RISCV64.stack child = nested initial := by
    change Region.mk (((child.regs.get? .x2).getD 0) - 112#64) 112 = _
    rw [sp, Option.getD_some]
    apply congrArg (fun a => (⟨a, 112⟩ : Region))
    change stackPointer initial - 112#64 - 112#64 = stackPointer initial - 224#64
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  have childOut (a : Address) (inside : (MsgFinish.RISCV64.output child).Contains a) :
      (output initial).Contains a := by
    have one := finish_header_one _ (sizeNat.symm ▸ small)
    change (MsgFinish.RISCV64.destination child).toNat ≤ a.toNat ∧ a.toNat <
      (MsgFinish.RISCV64.destination child).toNat + (24 + 1 + (MsgFinish.header (MsgFinish.RISCV64.length child)).length + (MsgFinish.RISCV64.length child).toNat) at inside
    rw [dst, one, sizeNat] at inside
    change (destination initial).toNat ≤ a.toNat ∧ a.toNat < (destination initial).toNat + 1304
    exact ⟨inside.1, by have := inside.2; omega⟩
  obtain ⟨after, trace, completed, afterFrame, count, afterSp, afterPc, _, bytes, noStackWrite⟩ :=
    finish_checked checked entry frame entered childStack childOut
  have savedCells : StackCells p initial after := by
    intro a inside
    exact (noStackWrite a inside).trans (cursor.memory a inside)
  obtain ⟨final, exited, finalFrame, pc, _, finalSp, finalSaved, unchanged⟩ :=
    exit_request_message entry afterFrame (afterPc.trans (congrArg some raEq)) (afterSp.trans sp) savedCells
  have childSP : MsgFinish.RISCV64.stackPointer child = (stack initial).base := by
    change (child.regs.get? .x2).getD 0 = _
    rw [sp]
    rfl
  refine ⟨child, after, final, trace, r54.append path, completed, count, exited, finalFrame, pc, finalSp, finalSaved,
    ?_, entered, ⟨childSP, scratchSame, raEq, sizeEq⟩⟩
  rw [← dst]
  have finalBytes := copy_input_mem (MsgFinish.RISCV64.layout p) unchanged
    (MsgFinish.RISCV64.output child).size (MsgFinish.RISCV64.destination child)
  rw [finalBytes, bytes]
  unfold MsgFinish.RISCV64.encoded MsgFinish.RISCV64.payload
  rw [typeEq, src, sizeNat]
  congr 1
  exact copy_input_mem (MsgFinish.RISCV64.layout p) (a := child) (b := s) rfl _ _

end Discv5.RequestMessage.RISCV64
