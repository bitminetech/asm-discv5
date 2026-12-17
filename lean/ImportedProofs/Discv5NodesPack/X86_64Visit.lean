import ImportedProofs.Discv5NodesPack.X86_64Push

namespace Discv5.NodesPack.X86_64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}


open PacketEncode.X86_64 (fixedRegs)

variable {n k : Nat} {j : Site} {R : Request} {I : Input}
variable {auth : MsgFinish.X86_64.Authority}

def resident (initial u : Cpu) : Cpu := {u with regs := {u.regs with rsp := (stack initial).base}}

structure Visit (l : Layout) (code : Address → Prop) (initial : Cpu) (flag : Word)
    (r : Request) (i : Input) (k n : Nat) (rec : Record) (s u : Cpu) : Prop where
  args : RecordArgs l rec u
  target : u.rip = childPC initial.rip .record
  back : Discv5.Model.ResultRecord.X86_64.link u = sitePC initial.rip 20
  regs : Registers l initial flag r (ix r k) (num n) (resident initial u)
  mem : Storage l code initial r i u
  start : (resident initial u).mem.readSize .q ((resident initial u).regs.rsp+0) = r.lo
  used : (resident initial u).mem.readSize .q ((resident initial u).regs.rsp+8) = bytes r k
  same : Unchanged l (byteView s.mem) (byteView u.mem)

variable {rec : Record} {u : Cpu}

theorem Visit.returned (o : Start l I R flag code initial) (w : Visit l code initial flag r i k n rec s u)
    (en : Discv5.Requirements.ResultRecord.X86_64.Entry (NodesSend.X86_64.recordAuthority auth) u) {xs} (body : Discv5.Requirements.ResultRecord.X86_64.Completed u t xs) :
    Group l code initial flag r i k n 20 t ∧ t.regs.rdx = rec.size ∧
    Unchanged l (byteView s.mem) (byteView t.mem) := by
  have h := w.regs
  have len := (w.args.returned en body).2
  have abi := links.record.abi (NodesSend.X86_64.recordAuthority auth) u t xs en body
  have keep := abi.2.1
  have sp : t.regs.rsp = (stack initial).base := by
    rw [abi.2.2,Discv5.Model.ResultRecord.X86_64.stack,w.args.sp,← o.sp,BitVec.sub_add_cancel]
  have mm := congrArg Cpu.mem keep
  change t.mem = u.mem at mm
  refine ⟨⟨⟨abi.1.trans w.back,
    ⟨(congrArg (fun z : Cpu => z.regs.r15) keep).trans h.work,
      (congrArg (fun z : Cpu => z.regs.r13) keep).trans h.idx,
      (congrArg (fun z : Cpu => z.regs.rbx) keep).trans h.limit,
      (congrArg (fun z : Cpu => z.regs.rbp) keep).trans h.mode,
      (congrArg (fun z : Cpu => z.regs.r12) keep).trans h.total,
      (congrArg (fun z : Cpu => z.regs.r14) keep).trans h.packets,
      (congrArg fixedRegs keep).trans h.fixed,sp,(congrArg Cpu.ms keep).trans w.args.live,
      (congrArg (fun z : Cpu => z.flags.df) keep).trans w.args.direction⟩,w.mem.copy mm⟩,?_,?_⟩,len,?_⟩
  · rw [mm,sp]
    exact w.start
  · rw [mm,sp]
    exact w.used
  · rw [mm]
    exact w.same

end Discv5.NodesPack.X86_64
