import ImportedProofs.Discv5RequestDispatch.Separate
import ImportedProofs.Discv5RequestDispatch.ARM64Message

namespace Discv5.RequestMessage.ARM64
open Arm64 Discv5.Baseline

structure DispatchMapping (s : State) (image : Address → Prop) : Prop where
  callerImage : ImageLoaded s.pc s.mem
  storeImage : StoreBE.ARM64.HasImage (storeTarget s.pc) s.mem
  uintImage : RLPUInt.ARM64.ImageLoaded (uintTarget s.pc) s.mem
  finishImage : MsgFinish.ARM64.ImageLoaded (finishTarget s.pc) s.mem
  headerImage : RLPHeader.ARM64.ImageLoaded (MsgFinish.ARM64.headerTarget (finishTarget s.pc)) s.mem
  copyImage : Copy.ARM64.ImageLoaded (MsgFinish.ARM64.copyTarget (finishTarget s.pc)) s.mem
  callerValid : (callerCode s).Valid
  calleesBelow : 0x2a00 ≤ s.pc.toNat
  stackRead : ∀ i < 96, s.mem.canRead ((stack s).base + BitVec.ofNat 64 i) 1 = true
  stackWrite : s.mem.canWrite (stack s).base 96 = true
  nestedRead : ∀ i < 96, s.mem.canRead ((nested s).base + BitVec.ofNat 64 i) 1 = true
  nestedWrite : s.mem.canWrite (nested s).base 96 = true
  requestRead : s.mem.canRead (requestLoan s).base (requestLoan s).size = true
  stateRead : s.mem.canRead (stateLoan s).base 8 = true
  sequenceRead : s.mem.canRead (sequenceLoan s).base 8 = true
  outputWrite : s.mem.canWrite (output s).base (output s).size = true
  temporaryWrite : s.mem.canWrite (temporary s).base (temporary s).size = true
  temporaryRead : s.mem.canRead (temporary s).base (temporary s).size = true
  returnOutside : ∀ loan ∈ code s, ¬loan.Contains (returnPC s)
  returnAligned : (returnPC s).toNat % 4 = 0
  returnExecutable : s.mem.canExec (returnPC s) 4 = true
  text : ∀ r ∈ code s, ∀ q, r.Contains q → image q

end Discv5.RequestMessage.ARM64

namespace Discv5.RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : State} {l : Layout} {i : Input} {q : Word}

open RequestMessage.ARM64

structure MessageArgs (l : Layout) (j : Fin 32) (s : State) : Prop where
  arch : l.isa = .arm64
  sp : s.sp = l.sp
  work : scratch s = l.scratch.base
  slot : request s = (record l j.val).base
  running : s.status = .Running
  state : context s = l.state
  count : (requestType s ≠ 1#8 → distanceCount s ≤ 3)

variable {j : Fin 32} {image : Address → Prop}

theorem message_data (input : Core s.mem l i)
    (work : scratch s = l.scratch.base) (slot : request s = (record l j.val).base)
    (fit : s.mem.read8 ((record l j.val).base+125) ≠ 1#8 →
      (s.mem.read8 ((record l j.val).base+136)).toNat ≤ 3) :
    context s = l.state ∧ (requestType s ≠ 1#8 → distanceCount s ≤ 3) := by
  unfold context requestType distanceCount
  rw [work,slot]
  exact ⟨input.state,fit⟩

namespace MessageArgs
variable (h : MessageArgs l j s)
include h

theorem room : 96+96 ≤ l.depth := by
  rw [Layout.depth_exact,h.arch]
  decide

theorem input_shape :
    [requestLoan s,stateLoan s,sequenceLoan s] = sources l j.val := by
  rw [requestLoan,stateLoan,sequenceLoan,h.slot,h.work,h.state]
  rfl

theorem output_shape :
    [stack s,nested s,temporary s,RequestMessage.ARM64.output s] = outputs l 96 := by
  rw [stack,nested,temporary,source,RequestMessage.ARM64.output,destination,h.work,h.sp]
  rfl

theorem aligned (g : Space l i image) : (s.sp).toNat % 16 = 0 := by
  rw [h.sp,g.valid.stackAlign,Layout.linkBytes,h.arch]
  rfl

theorem low (g : Space l i image) : 192 ≤ (s.sp).toNat := by
  rw [h.sp]
  exact h.room.trans g.valid.stackRoom

end MessageArgs

end Discv5.RequestDispatch.ARM64
