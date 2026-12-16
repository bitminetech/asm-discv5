import ImportedProofs.Discv5OnTalkReq.X86_64Store

namespace Discv5.OnTalkReq.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {id : Id} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

open PacketEncode.X86_64 (fixedRegs)

structure Parameters (l : Layout) (id : Id) (dest ret : Address) (s : Cpu) : Prop where
  pc : s.rip = dest
  link : continuation s = ret
  sp : s.regs.rsp = level l
  work : s.regs.rdi = l.scratch.base
  kind : s.regs.rsi = 6
  last : s.regs.rdx = ((Reply.payload l).base + BitVec.ofNat 64 (response id).payload.length)
  live : s.ms = none
  df : s.flags.df = false

theorem second_fixed (base : Address) (t : Cpu) :
    fixedRegs (second base t) = fixedRegs t := rfl

theorem end_address (l : Layout) (id : Id) :
    OnTalkReq.destination l id + 1 = (Reply.payload l).base + BitVec.ofNat 64 (response id).payload.length := by
  rw [length,BitVec.ofNat_add,OnTalkReq.destination,ReqidOut.endPointer,BitVec.add_assoc]
  rfl

theorem parameters (o : Start l i id code initial) (h : Back l initial t) (out : t.regs.rax = OnTalkReq.destination l id) :
    Parameters l id (childPC initial.rip .reply) (sitePC initial.rip 14) (second initial.rip t) := by
  exact ⟨rfl,Bucket.X86_64.read_write_word _ _ _,(congrArg (fun v => v-8#64) h.sp).trans o.sp,
    h.work,rfl,(congrArg (fun v => v+1) out).trans (end_address _ _),h.live,h.df⟩

end Discv5.OnTalkReq.X86_64
