import ImportedProofs.Discv5OnTalkReq.ARM64Effect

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

structure Back (l : Layout) (initial : State) (t : State) : Prop where
  pc : t.pc = (sitePC initial.pc 9)
  sp : t.sp = level l
  work : t.readReg64 (.gpr 28) = l.scratch.base
  live : t.status = .Running

theorem protected_regs {xs} (entry : ReqidOut.ARM64.Entry s)
    (run : ReqidOut.ARM64.Completed s t xs) : fixedRegs t = fixedRegs s := by
  have kept := (ReqidOut.ARM64.execution_of_completed ARM64.discv5_rlp_bytes.equal entry run).restored.preserved
  have a := congrArg State.vregs kept.ambient
  have b := congrArg State.fpsr kept.ambient
  have c := congrArg State.tpidrEl0 kept.ambient
  have d := kept.registers 18 (by decide)
  exact Prod.ext a (Prod.ext b (Prod.ext c d))

theorem first_fixed (initial : State) :
    fixedRegs (first initial) = fixedRegs initial := rfl

theorem Start.after_finish {xs} (o : Start l i id code initial) (entry : ReqidOut.ARM64.Entry (first initial))
    (run : ReqidOut.ARM64.Completed (first initial) t xs) : Back l initial t ∧ fixedRegs t = fixedRegs initial := by
  have abi := links.finish.abi (first initial) t xs entry run
  have regs := (protected_regs entry run).trans (first_fixed initial)
  refine ⟨?_,regs⟩
  exact ⟨run.2.1,abi.2.1.trans o.args.sp,(abi.2.2 28 (by decide) (by decide)).trans o.work,
    run.2.2⟩

end Discv5.OnTalkReq.ARM64
