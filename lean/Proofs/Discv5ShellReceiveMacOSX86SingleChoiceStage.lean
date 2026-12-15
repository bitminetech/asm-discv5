import Proofs.Discv5ShellReceiveMacOSX86ReceiveSignStage

namespace Discv5.ShellReceive.MacOS.X86_64

variable {watch : BitVec 64 → Prop}

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

namespace Timer

variable {pc : Nat} {op : Service} {site : Site pc op} {arg : NativeRequest}
    {abi : NativeVolatile} {r : Return} {l : Loader} {p : ProcessView}

open Discv5.ShellReceive.MacOSQueue (Queue CancelState)


open Discv5.ShellReceive.MacOSWait (WaitPlan)
variable {mode : WaitPlan}

theorem poll_choice_stage (d : Decision s exports c u) (loans : PollLoans s)
    (select : NoTimer (waitPlan s c)) (current : LoadedAt s u exports l) (area : LoadArea watch s p) :
    ∃ v, At s exports v 686 ∧ v.regs.rdx = pollTimeout (waitPlan s c) ∧
      Stage watch s exports u v l l 2 [] := by
  obtain ⟨xs,v,n,run,h,pc,timeout⟩ := clock_to_poll d loans.outside select loans.landing
  have quiet : Silent xs := by
    rw [timeout_trace d select run n pc]
    intro o m
    unfold timeoutTrace at m
    split at m
    · obtain rfl := List.mem_singleton.mp m;exact ⟨rfl,rfl⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl <;> exact ⟨rfl,rfl⟩
  have frame : Preserves s p u.mem v.mem := by
    intro a _
    exact run.block.frame fun o m => by simp [WriteOutside,(quiet o m).2]
  refine ⟨v,⟨h,pc⟩,timeout,Stage.widen (Stage.segment run current (current.frame area frame) area ?_) n⟩
  intro a _ o m
  obtain ⟨rd,wr⟩ := quiet o m
  simp [ReadOutside,WriteOutside,rd,wr]

end Timer

end Discv5.ShellReceive.MacOS.X86_64
