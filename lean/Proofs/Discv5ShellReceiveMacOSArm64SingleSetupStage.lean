import Proofs.Discv5ShellReceiveMacOSArm64SingleRecordStage

namespace Discv5.ShellReceive.MacOS.ARM64

variable {watch : BitVec 64 → Prop}

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult)
open Now (savedBase)

open Discv5.ShellNow.ARM64.System (sitePC)

namespace Timer

variable {c : Context} {s t : State} {n : Nat} {op : NativeService} {site : Service.Site n op}
    {arg : Request} {abi : ABICompletion} {r : ServiceReturn} {tr : List Observation} {l : Loader}


open Discv5.ShellReceive.MacOSWait (WaitPlan)
variable {mode : WaitPlan}

def singleSite : Service.Site 175 (.common .poll) :=
  ⟨pollImport,List.getElem_mem (by decide : 17 < armImages.length),rfl,rfl,rfl,
    by rw [Linked.length];decide⟩

def pollRecord (c : Context) (fd : BitVec 32) (m : Memory) :=
  m.read32 (c.sp+200) = fd ∧ m.read32 (c.sp+204) = 1

theorem single_setup_stage (h : Active c s) (target : WaitTarget c.base s mode)
    (single : mode = .immediate ∨ mode = .infinite) (grant : RecordLoans c.base s)
    (current : LoadedAt c s l) (area : LoadArea watch c) (socket : SocketArea watch c s) :
    ∃ v, Active c v ∧ v.pc = sitePC c.base 175 ∧
      request (.common .poll) v = pollRequest c.sp mode ∧
      pollRecord c ((pollSocket s).truncate 32) v.mem ∧
      PollBoundary c.base c.stop c.exports s (atPoll c.base c.exports v) c.process ∧
      Stage watch c s v l l 8 [] := by
  obtain ⟨u,act,frame,pc,timeout,first⟩ := poll_choice_stage h target single current area
  have fdEq : u.readReg64 (.gpr 19) = s.readReg64 (.gpr 19) := frame.args.socket
  have valid : RecordLoans c.base u :=
    ⟨by rw [frame.memory,fdEq];exact grant.read,
      by rw [frame.memory,frame.stack];exact grant.write,
      by rw [frame.stack];exact grant.space,act.aligned⟩
  have known : pollSocket u = pollSocket s := by rw [pollSocket,frame.memory,fdEq];rfl
  have access : SocketArea watch c u := by unfold SocketArea;rw [fdEq];exact socket
  have second := single_record_stage act pc valid first.loaded area access
  have initial : ErrorLoans c.base c.stop c.exports c.process u.sp (u.readReg64 (.gpr 21)) u.mem := by
    rw [act.stack,act.event];exact act.loans
  obtain ⟨_,_,_,next,live,sp,kept,post,fds,count,wait,fd,flags⟩ :=
    single_record initial valid pc act.live
  let v := recordState u 6
  have active : Active c v := act.replace sp kept live (by rw [← act.stack,← act.event];exact post)
  obtain ⟨_,_,_,_,_,args,mem,stack,running,regs,link⟩ :=
    poll_native mode post.idle.image live next (next ▸ post.idle.outside ⟨175,by decide⟩)
      post.imports h.slide fds count (wait.trans timeout)
  refine ⟨v,active,next,?_,?_,⟨link,running,stack.trans (sp.trans frame.stack),
    (frame.args.trans kept).trans regs,?_,?_⟩,first.append second⟩
  · rw [← active.stack]
    exact args
  · rw [pollRecord,← act.stack,← known];exact ⟨fd,flags⟩
  · rw [mem,h.stack,h.event];exact active.loans
  · rw [mem,← frame.memory,← frame.stack,← known];rfl

end Timer

end Discv5.ShellReceive.MacOS.ARM64
