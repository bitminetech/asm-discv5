import ImportedProofs.Discv5OnPing.X86_64Identifier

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

theorem protected_regs {xs} (entry : ReqidOut.X86_64.Entry (access auth) s)
    (run : ReqidOut.X86_64.Completed s t xs) : fixedRegs t = fixedRegs s := by
  have eq := congrArg fixedRegs (ReqidOut.X86_64.execution_of_completed
    X86_64.discv5_rlp_bytes.equal entry run).stable
  exact eq

theorem Start.id_done {xs} (o : Start l i r code initial)
    (back : Back l initial 15 s) (args : Args l r (identifierCall initial.rip s))
    (entry : ReqidOut.X86_64.Entry (access auth) (identifierCall initial.rip s))
    (frame : CallFrame l code (byteView (frameState initial).mem) (byteView (identifierCall initial.rip s).mem))
    (run : ReqidOut.X86_64.Completed (identifierCall initial.rip s) t xs) :
    Writing l r code initial 18 r.idBytes t := by
  have abi := links.finish.abi (access auth) (identifierCall initial.rip s) t xs entry run
  have out := finish_bytes args entry run
  have same := frame.partial.trans (finish_effect args o.space entry run)
  have regs : fixedRegs (identifierCall initial.rip s) = fixedRegs initial := back.fixed
  have kept := (protected_regs entry run).trans regs
  have ra : ReqidOut.X86_64.continuation (identifierCall initial.rip s) = sitePC initial.rip 18 :=
    Bucket.X86_64.read_write_word _ _ _
  refine ⟨abi.1.trans ra,?_,abi.2.2.2.2.2.2.2.1.trans back.work,
    abi.2.2.1.trans ?_,kept,run.2.2,abi.2.2.2.2.2.2.2.2.trans back.df,out.1,same,out.2⟩
  · rw [abi.2.1,args.sp,← o.sp,BitVec.sub_add_cancel]
  · exact congrArg (fun z => z+32#64) back.work

end Discv5.OnPing.X86_64
