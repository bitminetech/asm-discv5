import ImportedProofs.Discv5OnPing.ARM64Identifier

namespace Discv5.OnPing.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}

open PacketEncode.ARM64 (fixedRegs)

theorem protected_regs {xs} (entry : ReqidOut.ARM64.Entry s)
    (run : ReqidOut.ARM64.Completed s t xs) : fixedRegs t = fixedRegs s := by
  have kept := (ReqidOut.ARM64.execution_of_completed ARM64.discv5_rlp_bytes.equal entry run).restored.preserved
  have a := congrArg State.vregs kept.ambient
  have b := congrArg State.fpsr kept.ambient
  have c := congrArg State.tpidrEl0 kept.ambient
  have d := kept.registers 18 (by decide)
  exact Prod.ext a (Prod.ext b (Prod.ext c d))

theorem Start.id_done {xs} (o : Start l i r code initial)
    (back : Back l initial 14 s) (args : Args l r (identifierCall initial.pc s))
    (entry : ReqidOut.ARM64.Entry (identifierCall initial.pc s))
    (frame : CallFrame l code (pushed initial 6).mem (identifierCall initial.pc s).mem)
    (run : ReqidOut.ARM64.Completed (identifierCall initial.pc s) t xs) :
    Writing l r code initial 17 r.idBytes t := by
  have abi := links.finish.abi (identifierCall initial.pc s) t xs entry run
  have out := finish_bytes args entry run
  have same := frame.partial.trans (finish_effect args o.space entry run)
  have regs : fixedRegs (identifierCall initial.pc s) = fixedRegs initial := back.fixed
  have kept := (protected_regs entry run).trans regs
  exact ⟨run.2.1,abi.2.1.trans args.sp,(abi.2.2 28 (by decide) (by decide)).trans back.work,
    (abi.2.2 20 (by decide) (by decide)).trans (congrArg (fun z => z+32#64) back.work),
    kept,run.2.2,out.1,same,out.2⟩

end Discv5.OnPing.ARM64
