import Proofs.Discv5LocalRecordRISCV64Payload
import Proofs.Discv5EmitDoneRISCV64Jump

namespace Discv5.LocalRecord.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement Access executeScalar add_immediate word_regs put_replace)
open Discv5.EmitDone.RISCV64 (entered jump_link)

set_option Elab.async false
set_option maxRecDepth 7000
set_option maxHeartbeats 3600000
set_option linter.unusedSimpArgs false

def setDestination (p : Placement) (s : Machine) (base : Address) : Machine :=
  writeAdvance base 26 (countStored p s base) .x10 (payload p s).base (sitePC base 27)

def setSource (p : Placement) (s : Machine) (base : Address) : Machine :=
  writeAdvance base 27 (setDestination p s base) .x11 (bytesField s) (sitePC base 28)

def setCount (p : Placement) (s : Machine) (base : Address) : Machine :=
  writeAdvance base 28 (setSource p s base) .x12 (lengthWord p s) (sitePC base 29)

def copyResume (base : Address) : Address := sitePC base 30

def copyStart (p : Placement) (s : Machine) (base : Address) : Machine :=
  entered (setCount p s base) (copyPC base) (copyResume base)

structure CopyReady (p : Placement) (s u : Machine) (base : Address) : Prop where
  frame : Frame p s u
  pc : u.regs.get? .PC = some (copyPC base)
  sp : u.regs.get? .x2 = some (stack s).base
  link : u.regs.get? .x1 = some (copyResume base)
  dst : u.regs.get? .x10 = some (payload p s).base
  src : u.regs.get? .x11 = some (bytesField s)
  length : u.regs.get? .x12 = some (lengthWord p s)

def argumentsTrace (base : Address) : List Access :=
  [event base 26, event base 27, event base 28, event base 29]

theorem copy_arguments {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (fits : Fits p s) (start : Cursor p s base 23 (checkedLength p s base))
    (frame : Frame p s (countStored p s base)) :
    BodyReplay base (link s) (countStored p s base) (argumentsTrace base) (copyStart p s base) ∧
      CopyReady p s (copyStart p s base) base := by
  have room : 24 + originSize p s ≤ bufferSize p s := fits
  have enough : decide (¬Fits p s) = false := decide_eq_false (fun h => h fits)
  have header : ¬bufferSize p s < headerSize := by change ¬bufferSize p s < 24; omega
  have notSmall : decide (bufferSize p s < headerSize) = false := decide_eq_false header
  have ptr : Gpr.x18.read (prepared base 26 (countStored p s base)) = some (bufferRoot s) := by
    simp (config := {decide := true}) only [Gpr.read, prepared, countStored, offsetStored, stored, word_regs,
      offsetValue, checkedLength, availableReg, checkedHeader, branchAdvance, branchPrepared, enough,
      notSmall, Bool.false_eq_true, if_false, headerReg, sizeLoaded, lengthLoaded, failureCode, savedBuffer,
      writeAdvance, Gpr.write, read_put_other, read_put]
  have addDst : (executeScalar (siteAt 26).scalar).run (prepared base 26 (countStored p s base)) =
      .ok (.Retire_Success ()) (Gpr.x10.write (prepared base 26 (countStored p s base)) (payload p s).base) :=
    add_immediate 24 _ _ _ (Gpr.run_read _ _ _ ptr) (Gpr.run_write _ .x10 _)
  obtain ⟨dst, fdst⟩ := write_at (j := 27) entry frame (read_put _ _ _) .x10 _ 0 addDst rfl rfl
  have ptrSrc : Gpr.x9.read (prepared base 27 (setDestination p s base)) = some (stateRoot s) := by
    simp (config := {decide := true}) only [Gpr.read, prepared, setDestination, countStored, offsetStored,
      stored, word_regs, offsetValue, checkedLength, availableReg, checkedHeader, branchAdvance,
      branchPrepared, enough, notSmall, Bool.false_eq_true, if_false, headerReg, sizeLoaded, lengthLoaded,
      failureCode, savedBuffer, savedState, writeAdvance, Gpr.write, read_put_other, read_put]
  have addSrc : (executeScalar (siteAt 27).scalar).run (prepared base 27 (setDestination p s base)) =
      .ok (.Retire_Success ()) (Gpr.x11.write (prepared base 27 (setDestination p s base)) (bytesField s)) :=
    add_immediate 192 _ _ _ (Gpr.run_read _ _ _ ptrSrc) (Gpr.run_write _ .x11 _)
  obtain ⟨src, fsrc⟩ := write_at (j := 28) entry fdst (read_put _ _ _) .x11 _ 0 addSrc rfl rfl
  let beforeCount := prepared base 28 (setSource p s base)
  have len : Gpr.x19.read beforeCount = some (lengthWord p s) := by
    simp (config := {decide := true}) only [beforeCount, Gpr.read, prepared, setSource, setDestination,
      countStored, offsetStored, stored, word_regs, offsetValue, checkedLength, availableReg, checkedHeader,
      branchAdvance, branchPrepared, enough, notSmall, Bool.false_eq_true, if_false, headerReg, sizeLoaded,
      lengthLoaded, writeAdvance, Gpr.write, read_put_other, read_put]
  have moveCount : (executeScalar (siteAt 28).scalar).run beforeCount =
      .ok (.Retire_Success ()) (Gpr.x12.write beforeCount (lengthWord p s)) := by
    have read := Gpr.run_read beforeCount .x19 _ len
    change (execute_RTYPE (.Regidx 19) (.Regidx 0) (.Regidx 12) .ADD).run beforeCount = _
    simp only [execute_RTYPE, run_bind, run_pure]
    erw [show (rX_bits (.Regidx 0#5)).run beforeCount = .ok (0#64) beforeCount from rfl]
    dsimp only
    erw [read]
    dsimp only
    rw [BitVec.zero_add]
    erw [show (wX_bits (.Regidx 12#5) (lengthWord p s)).run beforeCount =
      .ok () (Gpr.x12.write beforeCount (lengthWord p s)) from Gpr.run_write _ .x12 _]
    rfl
  obtain ⟨cnt, fcnt⟩ := write_at (j := 29) entry fsrc (read_put _ _ _) .x12 _ 0 moveCount rfl rfl
  let ready := prepared base 29 (setCount p s base)
  have rp : ready.regs.get? .PC = some (sitePC base 29) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have nextPC : sitePC base 29 + BitVec.ofNat 64 (siteAt 29).encoding.width = copyResume base := by
    change base + 74#64 + 4#64 = base + 78#64
    rw [BitVec.add_assoc]
    rfl
  have rn : ready.regs.get? .nextPC = some (copyResume base) := (read_put _ _ _).trans (congrArg some nextPC)
  have target : sitePC base 29 + (-2426#21).signExtend 64 = copyPC base := by
    change base + 74#64 + (-2352#64 - 74#64) = base - 2352#64
    rw [BitVec.add_assoc]
    exact (congrArg (base + ·) (by decide : 74#64 + (-2352#64 - 74#64) = -2352#64)).trans (BitVec.sub_eq_add_neg ..).symm
  have lower := entry.codeBelow
  have align := entry.alignment
  have copyNat := BitVec.toNat_sub_of_le (show (2352#64).toNat ≤ base.toNat from lower)
  have alignment : Sail.BitVec.access (sitePC base 29 + (-2426#21).signExtend 64) 0 = 0#1 := by
    rw [target]
    apply halfword_aligned_of_toNat
    change (base - 2352#64).toNat % 2 = 0
    rw [copyNat]
    change (base.toNat - 2352) % 2 = 0
    omega
  have preparedFrame : Frame p s ready := fcnt.put .nextPC _ (by decide)
  let advanced := put (put (setCount p s base) .nextPC (copyPC base)) .x1 (copyResume base)
  have effect : (executeScalar (siteAt 29).scalar).run ready = .ok (.Retire_Success ()) advanced := by
    have jump := jump_link (-2426#21) _ _ rp rn alignment (entry.platform.profile ready preparedFrame.stable.1).1
    rw [target] at jump
    simpa only [ready, prepared, advanced, put_replace] using jump
  have changed : advanced.regs.get? .nextPC = some (copyPC base) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have jumped := step_with_entry entry fcnt (site_mem 29) (read_put _ _ _) effect changed
  change BodyReplay base (link s) (setCount p s base) [event base 29] (copyStart p s base) at jumped
  refine ⟨dst.append (src.append (cnt.append jumped)), ⟨?_, read_put _ _ _, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact ((fcnt.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl
  · simpa (config := {decide := true}) only [copyStart, entered, setCount, setSource, setDestination, countStored,
      offsetStored, offsetValue, stored, writeAdvance, prepared, Gpr.write, word_regs, read_put_other] using start.stack
  all_goals
    simp (config := {decide := true}) only [copyStart, entered, setCount, setSource, setDestination, writeAdvance,
      prepared, Gpr.write, read_put_other, read_put]

end Discv5.LocalRecord.RISCV64
