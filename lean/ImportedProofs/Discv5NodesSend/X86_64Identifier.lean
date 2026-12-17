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

theorem protected_regs {xs} (entry : ReqidOut.X86_64.Entry (access auth) s)
    (run : ReqidOut.X86_64.Completed s t xs) : fixedRegs t = fixedRegs s := by
  have eq := congrArg fixedRegs (ReqidOut.X86_64.execution_of_completed
    X86_64.discv5_rlp_bytes.equal entry run).stable
  exact eq

private theorem call_fixed (base : Address) (s : Cpu) :
    fixedRegs (identifierCall base s) = fixedRegs s := by
  have move (t : Cpu) (d : GPR) (v pc : Address) : fixedRegs (movePC t d v pc) = fixedRegs t := rfl
  have jump (t : Cpu) (pc ret : Address) : fixedRegs ((t.push .q ret).setRip pc) = fixedRegs t := rfl
  simp only [identifierCall,jump,move]

private theorem first_fixed (s : Cpu) : fixedRegs (first s) = fixedRegs s := by
  rw [first,call_fixed]
  rfl

namespace Start
variable (o : Start l i r code initial)
include o

theorem id_args : Args l r (first initial) := by
  have same := parsed_kept o.space o.save o.called_frame o.parsed
  exact ⟨o.arch,(congrArg (fun z => z-8#64) (setup_cursor initial).2.1).trans o.sp,o.work,same⟩

theorem id_entry (m : ReqidOut.X86_64.TalkMapping (access auth) (first initial) code) :
    ReqidOut.X86_64.Entry (access auth) (first initial) := by
  exact finish_entry o.id_args o.space m o.entry.running o.direction

theorem id_done {xs} (entry : ReqidOut.X86_64.Entry (access auth) (first initial))
    (run : ReqidOut.X86_64.Completed (first initial) t xs) :
    Writing l r code initial 13 r.idBytes t := by
  have fx : fixedRegs (first initial) = fixedRegs initial := first_fixed initial
  have abi := links.finish.abi (access auth) (first initial) t xs entry run
  have out := finish_bytes o.id_args entry run
  have same := o.called_frame.partial.trans (finish_effect o.id_args o.space entry run)
  have ra : ReqidOut.X86_64.continuation (first initial) = sitePC initial.rip 13 :=
    Bucket.X86_64.read_write_word _ _ _
  refine ⟨abi.1.trans ra,?_,abi.2.2.2.2.2.2.2.1.trans o.work,
    abi.2.2.1.trans o.lo,
    abi.2.2.2.1.trans o.hi,
    abi.2.2.2.2.1.trans o.total,
    abi.2.2.2.2.2.1.trans o.size,
    (protected_regs entry run).trans fx,run.2.2,abi.2.2.2.2.2.2.2.2.trans o.direction,out.1,same,out.2⟩
  rw [abi.2.1,o.id_args.sp,← o.sp,BitVec.sub_add_cancel]

end Start
end Discv5.NodesSend.X86_64
