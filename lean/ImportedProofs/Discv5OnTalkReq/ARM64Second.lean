import ImportedProofs.Discv5OnTalkReq.ARM64Store

namespace Discv5.OnTalkReq.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {id : Id} {code : Address → Prop}
variable {initial s t : State}

open PacketEncode.ARM64 (fixedRegs)

structure Parameters (l : Layout) (id : Id) (dest ret : Address) (s : State) : Prop where
  pc : s.pc = dest
  link : continuation s = ret
  sp : s.sp = level l
  work : s.readReg64 .x0 = l.scratch.base
  kind : s.readReg64 .x1 = 6
  last : s.readReg64 .x2 = ((Reply.payload l).base + BitVec.ofNat 64 (response id).payload.length)
  live : s.status = .Running

theorem second_fixed (base : Address) (t : State) :
    fixedRegs (second base t) = fixedRegs t := rfl

theorem end_address (l : Layout) (id : Id) :
    OnTalkReq.destination l id + 1 = (Reply.payload l).base + BitVec.ofNat 64 (response id).payload.length := by
  rw [length,BitVec.ofNat_add,OnTalkReq.destination,ReqidOut.endPointer,BitVec.add_assoc]
  rfl

theorem parameters (h : Back l initial t) (out : t.readReg64 .x0 = OnTalkReq.destination l id) :
    Parameters l id (childPC initial.pc .reply) (sitePC initial.pc 15) (second initial.pc t) := by
  exact ⟨rfl,rfl,h.sp,h.work,rfl,(congrArg (fun v => v+1) out).trans (end_address _ _),h.live⟩

end Discv5.OnTalkReq.ARM64
