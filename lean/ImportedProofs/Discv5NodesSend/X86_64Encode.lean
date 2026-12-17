import ImportedProofs.Discv5NodesSend.X86_64Writer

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
  refine ⟨abi.1.trans ready.back,?_,?_,?_,?_,?_,?_,?_,abi.2.2.1,?_,ptr,frame,stored⟩
  · rw [abi.2.1,args.sp,← o.sp,BitVec.sub_add_cancel]
  · exact (congrArg (fun u : Cpu => u.regs.r15) keep).trans ready.work
  · exact (congrArg (fun u : Cpu => u.regs.rbx) keep).trans ready.lo
  · exact (congrArg (fun u : Cpu => u.regs.rbp) keep).trans ready.hi
  · exact (congrArg (fun u : Cpu => u.regs.r12) keep).trans ready.total
  · exact (congrArg (fun u : Cpu => u.regs.r13) keep).trans ready.size
  · exact (congrArg fixedRegs keep).trans ready.fixed
  · exact (congrArg (fun u : Cpu => u.flags.df) keep).trans args.direction

theorem Prepared.header {j : Site} {a : Id} {v : Word} {xs}
    (o : Start l i r code initial) (ready : Prepared l r code initial j a s)
    (args : HeaderArgs l a v s)
    (bound : a.length + (RLPHeader.reference v 192#64).length ≤ (response r).payload.length)
    (entry : RLPHeader.X86_64.Entry (headerAuthority auth) s)
    (run : RLPHeader.X86_64.Completed s t xs) :
    Writing l r code initial j (a ++ (RLPHeader.reference v 192#64)) t := by
  have abi := links.header.abi (headerAuthority auth) s t xs entry run
  have keep := abi.2.2.2.symm
  obtain ⟨ptr,put⟩ := header_effect links.header args (slice o.space bound) entry run
  have frame := ready.frame.trans (put.frame o.space bound)
  have stored := put.stored o.space bound ready.stored
  refine ⟨abi.1.trans ready.back,?_,?_,?_,?_,?_,?_,?_,abi.2.2.1,?_,ptr,frame,stored⟩
  · rw [abi.2.1,args.sp,← o.sp,BitVec.sub_add_cancel]
  · exact (congrArg (fun u : Cpu => u.regs.r15) keep).trans ready.work
  · exact (congrArg (fun u : Cpu => u.regs.rbx) keep).trans ready.lo
  · exact (congrArg (fun u : Cpu => u.regs.rbp) keep).trans ready.hi
  · exact (congrArg (fun u : Cpu => u.regs.r12) keep).trans ready.total
  · exact (congrArg (fun u : Cpu => u.regs.r13) keep).trans ready.size
  · exact (congrArg fixedRegs keep).trans ready.fixed
  · exact (congrArg (fun u : Cpu => u.flags.df) keep).trans args.direction

theorem Writing.scalar (o : Start l i r code initial) (w : Writing l r code initial 13 r.idBytes s)
    (m : ScalarMapping auth (scalarCall initial.rip s) code) :
    Replay initial.rip (continuation initial) s (scalarEvents initial.rip (stack initial).base) (scalarCall initial.rip s) ∧
    Prepared l r code initial 16 r.idBytes (scalarCall initial.rip s) ∧
    ScalarArgs l r.idBytes r.total (scalarCall initial.rip s) ∧
    RLPUInt.X86_64.Entry (scalarAuthority auth) (scalarCall initial.rip s) := by
  have path := scalar_call o.entry (w.cursor o) (o.child .scalar)
  rw [w.sp] at path
  have same : CallFrame l code (byteView s.mem) (byteView (scalarCall initial.rip s).mem) := by
    apply call_frame o.space o.arch s.mem (s.regs.rsp-8) (sitePC initial.rip 16)
    rw [w.sp]; exact o.sp
  have frame := w.frame.trans same.partial
  have stored := same.stored o.space (Nat.le_trans (Nat.le_add_right _ _) (space_total r)) w.stored
  have arg : ScalarArgs l r.idBytes r.total (scalarCall initial.rip s) := by
    exact ⟨⟨o.arch,(congrArg (fun z => z-8#64) w.sp).trans o.sp,w.live,w.df⟩,w.ptr,w.total⟩
  exact ⟨path,⟨Bucket.X86_64.read_write_word _ _ _,w.work,w.lo,w.hi,w.total,w.size,w.fixed,frame,stored⟩,arg,
    scalar_entry o.space arg (slice o.space (space_total r)) m⟩

theorem Writing.header (o : Start l i r code initial) (w : Writing l r code initial 16 (mid r) s)
    (m : HeaderMapping auth (headerCall initial.rip s) code) :
    Replay initial.rip (continuation initial) s (headerEvents initial.rip (stack initial).base) (headerCall initial.rip s) ∧
    Prepared l r code initial 20 (mid r) (headerCall initial.rip s) ∧
    HeaderArgs l (mid r) r.size (headerCall initial.rip s) ∧
    RLPHeader.X86_64.Entry (headerAuthority auth) (headerCall initial.rip s) := by
  have path := header_call o.entry (w.cursor o) (o.child .header)
  rw [w.sp] at path
  have same : CallFrame l code (byteView s.mem) (byteView (headerCall initial.rip s).mem) := by
    apply call_frame o.space o.arch s.mem (s.regs.rsp-8) (sitePC initial.rip 20)
    rw [w.sp]; exact o.sp
  have frame := w.frame.trans same.partial
  have stored := same.stored o.space (Nat.le_trans (Nat.le_add_right _ _) (space_header r)) w.stored
  have arg : HeaderArgs l (mid r) r.size (headerCall initial.rip s) := by
    exact ⟨⟨o.arch,(congrArg (fun z => z-8#64) w.sp).trans o.sp,w.live,w.df⟩,w.ptr,w.size,rfl⟩
  exact ⟨path,⟨Bucket.X86_64.read_write_word _ _ _,w.work,w.lo,w.hi,w.total,w.size,w.fixed,frame,stored⟩,arg,
    header_entry o.space arg (slice o.space (space_header r)) m⟩

end Discv5.NodesSend.X86_64
