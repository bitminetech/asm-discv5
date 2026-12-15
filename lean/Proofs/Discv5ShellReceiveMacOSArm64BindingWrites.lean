import Proofs.Discv5ShellReceiveMacOSArm64Overlay

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult)
open Now (savedBase)

namespace Binding

def bindingWrites (slide stack api : Address) (i : Image (BitVec 32)) (pending : Bool) :
    ByteEdits :=
  if pending then
    edits64 (stack-16) ((BitVec.ofNat 32 i.bindIndex).zeroExtend 64) ++
    edits64 (stack-16+8) (armCookie+slide) ++ edits64 (i.pointerSlot+slide) api
  else []

theorem arrival_overlay (base binder api : Address) (i : Image (BitVec 32)) (s : State)
    (edits : ByteEdits) (pending : Bool) (aligned : (base-Linked.base) &&& 0xfff#64 = 0) :
    let writes := edits ++ bindingWrites (base-Linked.base) s.sp api i pending
    (arrival base binder api i (changeBytes edits s) pending).mem = overlay writes s.mem := by
  cases pending with
  | false =>
    simp only [bindingWrites,Bool.false_eq_true,if_false,List.append_nil]
    exact edited_memory s edits
  | true =>
    let slide := base-Linked.base
    let u := changeBytes edits s
    let v := beforeCommon i slide (helperState slide i u)
    let prep := v.writeReg64 (.gpr 17) (commonCookie v)
    have index : prep.readReg64 (.gpr 16) = (BitVec.ofNat 32 i.bindIndex).zeroExtend 64 := by
      simp [prep,v,beforeCommon,State.readReg64,State.writeReg64,State.setPC,RegFile.read,RegFile.write]
    have cookie : prep.readReg64 (.gpr 17) = armCookie+slide := by
      simp only [prep,State.readReg64,State.writeReg64,RegFile.read,RegFile.write]
      exact (common_slides v slide rfl aligned).1
    have stack := (edited_arguments s edits).stack
    simp only [arrival,bindingWrites,if_true,bound_memory,stack,
      overlay_append,overlay_word,edited_memory]
    rw [index,cookie]

end Binding

end Discv5.ShellReceive.MacOS.ARM64
