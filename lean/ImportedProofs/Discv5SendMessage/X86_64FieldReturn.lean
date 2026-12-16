import ImportedProofs.Discv5SendMessage.X86_64Minor

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}


variable {base : Address} {next : Site} {child t : Cpu}

theorem copy_resume {g} {trace}
    (call : FieldCall s child l .copy base next code)
    (a : l.isa = .x86_64) (run : PacketEncode.X86_64.CopyEffect g child t trace) : Resumed l s t base next := by
  have top : t.regs.rsp = (spillsArea l).base := by
    have stack : t.regs.rsp = child.regs.rsp + 8#64 := run.sp
    rw [stack,call.sp,← child_sp a]
    exact BitVec.sub_add_cancel _ _
  exact ⟨run.run.2.trans call.link,run.live,⟨
    (congrArg (fun z : Cpu => z.regs.r15) run.keep).trans call.work,
    (congrArg (fun z : Cpu => z.regs.rbx) run.keep).trans call.peer,
    (congrArg (fun z : Cpu => z.regs.rbp) run.keep).trans call.endpoint,
    (congrArg (fun z : Cpu => z.regs.r14) run.keep).trans call.state,
    (congrArg (fun z : Cpu => z.regs.r13) run.keep).trans call.head,
    top⟩,
    (congrArg (fun z : Cpu => z.regs.r12) run.keep).trans call.slot,
    (congrArg (fun z : Cpu => z.regs.r12) run.keep).trans call.probe⟩

theorem prefix_resume {trace}
    (call : FieldCall s child l .storeBE base next code)
    (a : l.isa = .x86_64) (run : PrefixEffect (childPC base .storeBE) child t trace) : Resumed l s t base next := by
  have top : t.regs.rsp = (spillsArea l).base := by
    have stack : t.regs.rsp = child.regs.rsp + 8#64 := run.sp
    rw [stack,call.sp,← child_sp a]
    exact BitVec.sub_add_cancel _ _
  exact ⟨run.run.returns.trans call.link,run.live,⟨
    (congrArg (fun z : Regs => z.r15) run.keep).trans call.work,
    (congrArg (fun z : Regs => z.rbx) run.keep).trans call.peer,
    (congrArg (fun z : Regs => z.rbp) run.keep).trans call.endpoint,
    (congrArg (fun z : Regs => z.r14) run.keep).trans call.state,
    (congrArg (fun z : Regs => z.r13) run.keep).trans call.head,
    top⟩,
    (congrArg (fun z : Regs => z.r12) run.keep).trans call.slot,
    (congrArg (fun z : Regs => z.r12) run.keep).trans call.probe⟩

end Discv5.SendMessage.X86_64
