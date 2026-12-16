import ImportedProofs.Discv5OnPing.X86_64Ready

namespace Discv5.OnPing.X86_64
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

theorem Prepared.scalar {j : Site} {a : Id} {v : Word} {xs}
    (o : Start l i r code initial) (ready : Prepared l r code initial j a s)
    (args : ScalarArgs l a v s)
    (bound : a.length + (RLPUInt.reference v).length ≤ (response r).payload.length)
    (entry : RLPUInt.X86_64.Entry (scalarAuthority auth) s)
    (run : RLPUInt.X86_64.Completed s t xs) :
    Writing l r code initial j (a ++ (RLPUInt.reference v)) t := by
  have abi := links.scalar.abi (scalarAuthority auth) s t xs entry run
  have keep := abi.2.2.2.symm
  obtain ⟨ptr,put⟩ := scalar_effect links.scalar args (slice o.space bound) entry run
  have frame := ready.frame.trans (put.frame o.space bound)
  have stored := put.stored o.space bound ready.stored
  refine ⟨abi.1.trans ready.back,?_,?_,?_,?_,abi.2.2.1,?_,ptr,frame,stored⟩
  · rw [abi.2.1,args.sp,← o.sp,BitVec.sub_add_cancel]
  · exact (congrArg (fun u : Cpu => u.regs.r15) keep).trans ready.work
  · exact (congrArg (fun u : Cpu => u.regs.rbx) keep).trans ready.endpoint
  · exact (congrArg fixedRegs keep).trans ready.fixed
  · exact (congrArg (fun u : Cpu => u.flags.df) keep).trans args.direction

theorem Prepared.bytes {j : Site} {xs}
    (o : Start l i r code initial) (ready : Prepared l r code initial j (mid r) s)
    (args : BytesArgs l r s)
    (bound : (mid r).length + r.ipBytes.length ≤ (response r).payload.length)
    (entry : RLPBytes.X86_64.Entry (bytesAuthority auth) s)
    (run : RLPBytes.X86_64.Completed s t xs) :
    Writing l r code initial j ((mid r) ++ r.ipBytes) t := by
  have abi := links.bytes.abi (bytesAuthority auth) s t xs entry run
  have keep := abi.2.2.2.symm
  obtain ⟨ptr,put⟩ := bytes_effect links.bytes args (slice o.space bound) entry run
  have frame := ready.frame.trans (put.frame o.space bound)
  have stored := put.stored o.space bound ready.stored
  refine ⟨abi.1.trans ready.back,?_,?_,?_,?_,abi.2.2.1,?_,ptr,frame,stored⟩
  · rw [abi.2.1,args.sp,← o.sp,BitVec.sub_add_cancel]
  · exact (congrArg (fun u : Cpu => u.regs.r15) keep).trans ready.work
  · exact (congrArg (fun u : Cpu => u.regs.rbx) keep).trans ready.endpoint
  · exact (congrArg fixedRegs keep).trans ready.fixed
  · exact (congrArg (fun u : Cpu => u.flags.df) keep).trans args.direction

end Discv5.OnPing.X86_64
