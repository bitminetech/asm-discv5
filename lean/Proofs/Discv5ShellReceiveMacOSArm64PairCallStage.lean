import Proofs.Discv5ShellReceiveMacOSArm64PairData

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

variable {due origin : Nat} {poll : PairPollResult due origin}

def pairCheck (c : Context) (out : PairOutput poll) (abi : ABICompletion) : Contract :=
  expects (.common .poll) (.common (.poll (c.sp+200) 2 0xffffffff)) c.sp
    (sitePC c.base 91) abi (fun dest reply => reply = pairReply c dest poll out)

theorem pair_call_stage (a : Area c) (x : WritePoint c s 82)
    (fd : s.mem.canRead (s.readReg64 (.gpr 19)) 8 = true)
    (abi : ABICompletion) (out : PairOutput poll)
    (current : LoadedAt c s l) (area : LoadArea watch c) (socket : SocketArea watch c s) :
    let u := pollArgs s 8
    ∃ front stub v, Segment c.base c.stop s front u ∧
      PollArray c.sp (pollSocket s) (s.mem.read32 (c.sp+208)) u.mem ∧
      Invocation c Service.pairPoll u (.common (.poll (c.sp+200) 2 0xffffffff)) abi
        (pairReply c u poll out) stub v ∧
      front.length + 1 + stub.length = 12 ∧ Active c v ∧ v.pc = sitePC c.base 91 ∧
      Kept s v ∧ v.readReg64 .x0 = out.value ∧
      v.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
      v.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
      v.mem = pairMemory c u.mem poll ∧ Changes (working c) s.mem v.mem ∧
      Stage watch c s v l (l.advance c Service.pairPoll.image) 20 [pairCheck c out abi] := by
  obtain ⟨front,n,init,y,k,mem,f,g,args⟩ := pair_setup a x fd
  let u := pollArgs s 8
  obtain ⟨stub,v,m,call,post⟩ := invoke Service.pairPoll y.active y.pc _ args abi (pairReply c u poll out)
  have mapped := pair_access (m := u.mem) a ⟨y.active.loans,y.write⟩ poll
  have live := y.active.post post mapped.loans
  have writes : v.mem = pairMemory c u.mem poll := post.memory
  have changes : Changes (working c) s.mem v.mem := by
    rw [writes]
    exact Changes.trans (by rw [show u.mem = _ from mem]; exact poll_work ..) (pair_work c u.mem poll)
  have layout : PollArray c.sp (pollSocket s) (s.mem.read32 (c.sp+208)) u.mem := by
    rw [show u.mem = _ from mem]; exact poll_array a _ _
  have first := pair_setup_stage a x fd current area socket
  have last := (call.pair_visit y.active first.loaded area).stage
  exact ⟨front,stub,v,init,layout,call,by rw [n,m],live,post.pc,k.trans post.args,post.value,
    (post.kept 22 (by decide) (by decide)).trans f,
    (post.kept 23 (by decide) (by decide)).trans g,writes,changes,first.append last⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
