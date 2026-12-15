import Proofs.Discv5ShellReceiveMacOSX86SingleRecordStage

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

def singleSite : Site 719 .poll :=
  ⟨pollImport,poll_member,rfl,rfl,rfl,by decide +kernel,141,by decide +kernel⟩

def singleRequest (s : Cpu) (mode : WaitPlan) : NativeRequest :=
  .poll (sp s+152) 1 (UInt32.ofBitVec ((pollTimeout mode).truncate 32))

theorem single_setup_stage (d : Decision s exports c u) (loans : PollLoans s)
    (select : NoTimer (waitPlan s c)) (a : Layout s p)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p) (socket : SocketArea watch s) :
    ∃ v, At s exports v 686 ∧ At s exports (singlePollCall v) 719 ∧
      stackRequest .poll (singlePollCall v) = singleRequest s (waitPlan s c) ∧
      SingleRecord s (sp s) (pushed s 719 (singlePollCall v).mem) ∧
      Stage watch s exports u (singlePollCall v) l l 7 [] := by
  obtain ⟨v,h,timeout,first⟩ := poll_choice_stage d loans select current area
  obtain ⟨point,second⟩ := single_record_stage h loans a first.loaded area socket
  obtain ⟨_,_,_,_,_,_,_,_,fds,count,wait⟩ :=
    poll_setup_segment h.toContext loans.outside h.site (by rw [h.stack];exact loans.record)
  have pos : v.regs.rsp = sp s := h.stack
  refine ⟨v,h,point,?_,?_,first.append second⟩
  · simp only [stackRequest,request,fds,count,wait,timeout,pos];rfl
  · have data := poll_record h.toContext
    rw [pos] at data
    exact record_after_call data _

end Timer

end Discv5.ShellReceive.MacOS.X86_64
