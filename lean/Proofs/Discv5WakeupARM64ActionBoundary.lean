import Proofs.Discv5WakeupARM64Prepare
import Requirements.Discv5ActionARM64

namespace Discv5.Wakeup.ARM64

open Arm64 Discv5.Baseline
open Discv5.Action.ARM64 (sitePC writeAt)
open Discv5.Bucket.ARM64 (pushed)

def actionBoundary (s : State) : State :=
  let p := pushed s 6
  let q := writeAt p 1 kind (actionPC s.pc)
  let r := writeAt q 2 (BitVec.ofNat 64 length) (actionPC s.pc)
  writeAt r 30 (actionResume s.pc) (actionPC s.pc)

structure ActionView (a b : State) : Prop where
  pc : a.pc = b.pc
  stack : a.sp = b.sp
  live : a.status = b.status
  mem : a.mem = b.mem
  scratch : a.readReg64 .x0 = b.readReg64 .x0
  size : a.readReg64 .x2 = b.readReg64 .x2
  link : a.readReg64 .lr = b.readReg64 .lr

theorem ActionView.entry {actual : Nat} {a b : State} (view : ActionView a b)
    (entry : Discv5.Action.ARM64.Entry actual b) :
    Discv5.Action.ARM64.Entry actual a := by
  have continuation : Discv5.Action.ARM64.continuation a = Discv5.Action.ARM64.continuation b := view.link
  have caller : Discv5.Action.ARM64.callerCode a = Discv5.Action.ARM64.callerCode b := by
    unfold Discv5.Action.ARM64.callerCode
    rw [view.pc]
  have callee : Discv5.Action.ARM64.calleeCode a = Discv5.Action.ARM64.calleeCode b := by
    unfold Discv5.Action.ARM64.calleeCode
    rw [view.pc]
  have frame : Discv5.Action.ARM64.frame a = Discv5.Action.ARM64.frame b := by
    unfold Discv5.Action.ARM64.frame
    rw [view.stack]
  have input : Discv5.Action.ARM64.scratchField a = Discv5.Action.ARM64.scratchField b := by
    unfold Discv5.Action.ARM64.scratchField
    rw [view.scratch]
  have scratch : Discv5.Action.ARM64.scratchLoan a = Discv5.Action.ARM64.scratchLoan b := by
    unfold Discv5.Action.ARM64.scratchLoan
    rw [input]
  have buffer : Discv5.Action.ARM64.buffer a = Discv5.Action.ARM64.buffer b := by
    unfold Discv5.Action.ARM64.buffer
    rw [view.mem, input]
  have count : Discv5.Action.ARM64.countField a = Discv5.Action.ARM64.countField b := by
    unfold Discv5.Action.ARM64.countField
    rw [buffer]
  have capacity : Discv5.Action.ARM64.capacity a = Discv5.Action.ARM64.capacity b := by
    unfold Discv5.Action.ARM64.capacity
    rw [view.mem, buffer]
  have used : Discv5.Action.ARM64.used a = Discv5.Action.ARM64.used b := by
    unfold Discv5.Action.ARM64.used
    rw [view.mem, count]
  have loan : Discv5.Action.ARM64.loan a = Discv5.Action.ARM64.loan b := by
    unfold Discv5.Action.ARM64.loan
    rw [buffer, capacity]
  have size : Discv5.Action.ARM64.size a = Discv5.Action.ARM64.size b := congrArg BitVec.toNat view.size
  exact {
    running := view.live.trans entry.running
    callerImage := by simpa only [view.pc, view.mem] using entry.callerImage
    calleeImage := by simpa only [view.pc, view.mem] using entry.calleeImage
    callerValid := by simpa only [caller] using entry.callerValid
    childValid := by simpa only [callee] using entry.childValid
    childBelow := by simpa only [view.pc] using entry.childBelow
    distinctCode := by simpa only [caller, callee] using entry.distinctCode
    stackLower := by simpa only [view.stack] using entry.stackLower
    stackAligned := by simpa only [view.stack] using entry.stackAligned
    stackReadable := by simpa only [view.mem, frame] using entry.stackReadable
    stackWritable := by simpa only [view.mem, frame] using entry.stackWritable
    inputAddressValid := by simpa only [view.scratch] using entry.inputAddressValid
    scratchReadable := by simpa only [view.mem, input] using entry.scratchReadable
    countReadable := by simpa only [view.mem, count] using entry.countReadable
    sizeReadable := by simpa only [view.mem, buffer] using entry.sizeReadable
    scratchAligned := by simpa only [input] using entry.scratchAligned
    bufferAligned := by simpa only [buffer] using entry.bufferAligned
    bufferValid := by simpa only [buffer] using entry.bufferValid
    sizeHeader := by simpa only [capacity] using entry.sizeHeader
    usedFits := by simpa only [used] using entry.usedFits
    usedAligned := by simpa only [used] using entry.usedAligned
    requestFitsHeader := by simpa only [size] using entry.requestFitsHeader
    requestAligned := by simpa only [size] using entry.requestAligned
    bufferWritable := by simpa only [view.mem, buffer] using entry.bufferWritable
    frameApart := by simpa only [frame, caller, callee, scratch, loan] using entry.frameApart
    bufferApart := by simpa only [loan, caller, callee, scratch] using entry.bufferApart
    continuationAligned := by simpa only [continuation] using entry.continuationAligned
    continuationExec := by simpa only [view.mem, continuation] using entry.continuationExec
    continuationOutside := by simpa only [continuation, caller, callee] using entry.continuationOutside
    continuationStable := by simpa only [continuation, frame, loan] using entry.continuationStable
  }

structure ReadProjection (initial : State) : Prop where
  scratchState : (pushed initial 6).mem.canRead (scratchStateField (initial.readReg64 .x0)) 8 = true
  ping : (pushed initial 6).mem.canRead (pingAddress (statePointer (pushed initial 6))) 8 = true
  refresh : (pushed initial 6).mem.canRead (refreshAddress (statePointer (pushed initial 6))) 8 = true
  requests : ScanReadable (pushed initial 6).mem (statePointer (pushed initial 6) + requestOffset) 32

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
theorem prepared_action {s : State}
    (entry : FrameEntry s) (reads : ReadProjection s) :
    ∃ t, Replay s.pc (continuation s) s
      (Discv5.Bucket.ARM64.setupTrace s ++ beforeActionTrace s.pc (pushed s 6)) t ∧
    ActionView t (actionBoundary s) ∧ t.readReg64 .x1 = kind ∧
      t.readReg64 (.gpr 20) =
        earliest (pingTime (pushed s 6)) (refreshTime (pushed s 6)) (requests (pushed s 6)) ∧
      t.tpidrEl0 = s.tpidrEl0 ∧ t.symtab = s.symtab := by
  let p := pushed s 6
  have pMem : p.mem = s.mem.writeBytes (stack s).base (Discv5.Bucket.ARM64.savedBytes s 6) := by
    simp only [p, pushed, State.setMem, State.writeReg64, State.setPC, stack]
  have image : ImageLoaded s.pc p.mem := by
    rw [pMem]
    exact caller_image_after_pushes entry (by rw [Discv5.Bucket.ARM64.saved_length]; decide)
  have internal : ∀ i : Site, sitePC s.pc i ≠ continuation s := by
    intro i equal
    apply entry.continuationOutside
    rw [← equal]
    apply Discv5.Bucket.ARM64.offset_in entry.codeValid
    change 4 * i.val < 164
    have := i.isLt
    omega
  have cursor : Cursor s.pc (continuation s) 7 p := ⟨image, entry.running, rfl, internal⟩
  obtain ⟨t, body, pc, lr, mem, scratch, kindReg, count, deadline, frame⟩ :=
    invoke_from_start cursor reads.scratchState reads.ping reads.refresh reads.requests
  exact ⟨t, (setup entry).append body,
    ⟨pc, frame.stack, frame.live, mem, scratch, count, lr⟩, kindReg, deadline, frame.thread, frame.symbols⟩

end Discv5.Wakeup.ARM64
