import ImportedProofs.Discv5NodesSend.ARM64Writer

namespace Discv5.NodesSend.ARM64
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

namespace Start
variable (o : Start l i r code initial)
include o

theorem id_args : Args l r (first initial) := by
  have same := parsed_kept o.space o.save (called_frame (l := l) (code := code) (initial := initial)) o.parsed
  exact ⟨o.arch,o.sp,o.work,same⟩

theorem id_entry (m : ReqidOut.ARM64.TalkMapping (first initial) code) :
    ReqidOut.ARM64.Entry (first initial) := by
  exact finish_entry o.id_args o.space m o.entry.running

theorem id_done {xs} (entry : ReqidOut.ARM64.Entry (first initial))
    (run : ReqidOut.ARM64.Completed (first initial) t xs) :
    Writing l r code initial 13 r.idBytes t := by
  have fx : fixedRegs (first initial) = fixedRegs initial := rfl
  have abi := links.finish.abi (first initial) t xs entry run
  have out := finish_bytes o.id_args entry run
  have same := (called_frame (l := l) (code := code) (initial := initial)).partial.trans (finish_effect o.id_args o.space entry run)
  exact ⟨run.2.1,abi.2.1.trans o.id_args.sp,(abi.2.2 28 (by decide) (by decide)).trans o.work,
    (abi.2.2 19 (by decide) (by decide)).trans o.lo,
    (abi.2.2 20 (by decide) (by decide)).trans o.hi,
    (abi.2.2 21 (by decide) (by decide)).trans o.total,
    (abi.2.2 22 (by decide) (by decide)).trans o.size,
    (protected_regs entry run).trans fx,run.2.2,out.1,same,out.2⟩

end Start
end Discv5.NodesSend.ARM64
