import ImportedProofs.Discv5NodesSend.X86_64Call

namespace Discv5.NodesSend.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

open PacketEncode.X86_64 (fixedRegs)

variable {k : Nat} {a : Id} {rec : Record}

structure Written (l : Layout) (r : Request) (code : Address → Prop)
    (initial : Cpu) (k : Nat) (a : Id) (s : Cpu) : Prop where
  pc : s.rip = sitePC initial.rip 29
  sp : s.regs.rsp = (stack initial).base
  work : s.regs.r15 = l.scratch.base
  lo : s.regs.rbx = (index r k)
  hi : s.regs.rbp = r.hi
  fixed : fixedRegs s = fixedRegs initial
  live : s.ms = none
  df : s.flags.df = false
  ptr : s.regs.rax = atField l a.length
  frame : PartialFrame l code r (byteView (frameState initial).mem) (byteView s.mem)
  stored : Stored (byteView s.mem) l a

theorem Called.record {xs} (o : Start l i r code initial) (h : Called l r code initial k a 26 s)
    (args : RecordArgs l rec s)
    (entry : Discv5.Requirements.ResultRecord.X86_64.Entry (recordAuthority auth) s)
    (run : Discv5.Requirements.ResultRecord.X86_64.Completed s t xs) :
    Here l r code initial k a 26 t := by
  have abi := links.record.abi (recordAuthority auth) s t xs entry run
  have keep := abi.2.1
  have sp : t.regs.rsp = (stack initial).base := by
    rw [abi.2.2,Discv5.Model.ResultRecord.X86_64.stack,args.sp,← o.sp,BitVec.sub_add_cancel]
  have mm := congrArg Cpu.mem keep
  change t.mem = s.mem at mm
  refine ⟨⟨(congrArg (fun z : Cpu => z.regs.r15) keep).trans h.work,
    (congrArg (fun z : Cpu => z.regs.rbx) keep).trans h.idx,
    (congrArg (fun z : Cpu => z.regs.rbp) keep).trans h.limit,
    (congrArg (fun z : Cpu => z.regs.r14) keep).trans h.ptr,
    (congrArg fixedRegs keep).trans h.fixed,?_,?_⟩,abi.1.trans h.back,sp,
    (congrArg Cpu.ms keep).trans args.live,(congrArg (fun z : Cpu => z.flags.df) keep).trans args.direction⟩
  · rw [mm]; exact h.frame
  · rw [mm]; exact h.stored

theorem Called.copy {xs} (o : Start l i r code initial) (h : Called l r code initial k a 29 s)
    (args : CopyArgs l a rec s)
    (space : a.length + rec.bytes.length ≤ (response r).payload.length)
    (entry : Copy.X86_64.Entry (copyAuthority auth) s)
    (run : Copy.X86_64.Completed s t xs) :
    Written l r code initial k (a ++ rec.bytes) t := by
  have abi := links.copy.abi (copyAuthority auth) s t xs entry run
  obtain ⟨ptr,write⟩ := args.effect entry run
  have frame := h.frame.trans (write.frame o.space space)
  have stored := write.stored o.space space h.stored
  have keep := abi.1
  have sp : t.regs.rsp = (stack initial).base := by
    rw [abi.2.1,args.sp,← o.sp]
    exact BitVec.sub_add_cancel _ _
  exact ⟨abi.2.2.trans h.back,sp,(congrArg (fun z : Cpu => z.regs.r15) keep).trans h.work,
    (congrArg (fun z : Cpu => z.regs.rbx) keep).trans h.idx,
    (congrArg (fun z : Cpu => z.regs.rbp) keep).trans h.limit,
    (congrArg fixedRegs keep).trans h.fixed,(congrArg Cpu.ms keep).trans args.live,
    (congrArg (fun z : Cpu => z.flags.df) keep).trans args.direction,ptr,frame,stored⟩

end Discv5.NodesSend.X86_64
