import Proofs.Discv5ShellReceiveMacOSX86RecordTrace

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSWait (WaitPlan)
namespace Timer

variable {tr : Trace} {p : ProcessView} {rights : Clock.Rights} {req : ReceiveRequest}

def toPoll (s : Cpu) (mode : WaitPlan) := guardTrace s ++ (timeoutTrace s.rip mode ++ recordTrace s) ++
  [Access.mk (s.rip+719) 5 none (some (sp s-8,8))]

def pollTrace (s : Cpu) (mode : WaitPlan) : List Access :=
  guardTrace s ++ (timeoutTrace s.rip mode ++ recordTrace s) ++
    [⟨s.rip+719,5,none,some (sp s-8,8)⟩,Binding.trampolineTrace s.rip pollImport]

theorem Execution.poll (h : Execution s exports api c tr actions t)
    (e : SingleEntry s exports p api rights req) (mode : NoTimer (waitPlan s c))
    (layout : ExportLayout s.rip exports) (last : ExternalPC s.rip t.rip) :
    ∃ v rest, tr.body = pollTrace s (waitPlan s c) ++ rest ∧
      PollEntry s v exports (waitPlan s c) ∧
      Starts s api c tr (toPoll s (waitPlan s c)) (beforeService pollImport (singlePollCall v)) ∧
      Starts s api c tr (pollTrace s (waitPlan s c)) (pollAt exports v) ∧
      Replay s.rip (continuation s) exports (pollAt exports v) rest actions t := by
  obtain ⟨u,tail,eq,d,⟨_,now,headRun⟩,run⟩ := h.guard e layout last
  have loans := e.setup.call
  obtain ⟨front,v,n,choice,start,pc,timeout⟩ := clock_to_poll d loans.outside mode loans.landing
  obtain ⟨setup,m,args,saved,next,live,stack,_,fds,count,wait⟩ :=
    poll_setup_segment start loans.outside pc (by rw [start.stack]; exact loans.record)
  have grant : ServiceLoans s (singlePollCall v) exports pollImport :=
    ⟨saved,live,next,by rw [next]; exact loans.outside 141,loans.target,
      by rw [stack,start.stack]; exact loans.separate,by rw [stack,start.stack]; exact loans.stack⟩
  obtain ⟨called,_,mem,regs,_⟩ := service_call poll_member (by decide +kernel) grant
  have lead := (choice.append args).block.append (invocation_trace poll_member grant)
  rw [timeout_trace d mode choice n pc, record_trace start pc args m,
    invocation_access,if_neg (by decide +kernel : pollImport.callOffset ≠ 937),next,stack,start.stack] at lead
  obtain ⟨rest,cut,back⟩ := Series.localPrefix (replay_rules layout) run last.outside lead
  refine ⟨v,rest,?_,⟨start,grant,called,called.2.2,?_,?_⟩,⟨_,now,?_⟩,⟨_,now,?_⟩,back⟩
  · simp only [eq,cut,pollTrace,List.append_assoc,sp]
  · simp only [request,pollAt,regs,fds,count,wait,timeout]
    rfl
  · rw [pollAt,mem,stack]
    exact record_after_call (poll_record start) _
  · have raw := (headRun.append (choice.append args).block).append called.1.block
    rw [timeout_trace d mode choice n pc,record_trace start pc args m,invocation_access,
      if_neg (by decide +kernel : pollImport.callOffset ≠ 937),next,stack,start.stack] at raw
    exact raw
  · simpa only [pollTrace,sp,List.append_assoc] using (headRun.append lead)

end Timer

end Discv5.ShellReceive.MacOS.X86_64
