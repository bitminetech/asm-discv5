import Proofs.Discv5ShellReceiveMacOSArm64SingleIdle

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

open Discv5.ShellReceive (Event received)
variable {req : ReceiveRequest}

def singleTailChecks (c : Context) (poll : SocketPoll mode) (receive lookup : ABICompletion)
    (reply : NativeReceive req) : List Contract :=
  match poll with
  | .ready .. => datagramChecks c receive lookup reply
  | .error .. => [lookupCheck c 209 lookup]
  | _ => []

theorem single_tail {api : State} {poll : SocketPoll mode}
    (h : Active c s) (pc : s.pc = sitePC c.base (pollDest poll)) (safe : EventApart s)
    (response : PollReply poll c.process api r) (mem : s.mem = r.memory)
    (current : LoadedAt c s l) (area : LoadArea watch c) (socket : SocketArea watch c s)
    (output : ReceiveArea watch c) (child : ChildArea watch c) (idle : IdleArea watch c)
    (receive lookup : ABICompletion) (reply : NativeReceive req)
    (tailSpace : TailClear watch c.event reply.value.toNat)
    (ready : pollDest poll = 180 → ReadyLoans c.base c.stop c.exports s c.process receive reply) :
    ∃ xs events out event, xs.length ≤ 98 ∧
      Guarded (SafeAccess watch) (SafeBoundary watch c.base)
        (LinkedStep c.base c.stop) (Perform c.base c.exports)
        (Binding.ResolveEvent c.base l.binder c.exports) (changeBytes l.writes s) xs events out
        (singleTailChecks c poll receive lookup reply) ∧
      Reloaded s out ∧ EventImage out.mem c.event event ∧
      poll.finish req reply.reply = .returned event := by
  have spec := response.result
  have move {t : State} (back : Reloaded s t) (edits : ByteEdits) :
      Reloaded s (changeBytes edits t) := by
    refine ByteEdits.preserve (P := Reloaded s) back ?_
    intro v prev _ _
    exact ⟨prev.live,prev.stack,prev.status,prev.x19,prev.x20,prev.x21,prev.x22,
      prev.x23,prev.x24,prev.fp,prev.link,prev.pc⟩
  cases poll with
  | pending | canceled => contradiction
  | timeout now =>
    obtain ⟨out,stage,back,img⟩ := single_timeout h pc safe current area idle
    obtain ⟨xs,events,n,cert⟩ := stage.path
    exact ⟨xs,events,_,.idle 0,by omega,cert,move back _,idle_code_edits img stage.loaded idle,rfl⟩
  | error errno pos =>
    have read : s.mem.read32 c.process.errnoAddress = errno.toBitVec := by rw [mem];exact spec.2
    obtain ⟨out,stage,back,img⟩ := single_error h pc safe current area idle lookup errno read
    obtain ⟨xs,events,n,cert⟩ := stage.path
    exact ⟨xs,events,_,nativeIdle errno,by omega,cert,move back _,idle_code_edits img stage.loaded idle,rfl⟩
  | ready flags nz =>
    obtain ⟨xs,events,out,n,cert,back,img⟩ := datagram_path h.stack h.event current area socket
      output child idle receive lookup reply tailSpace (ready rfl)
    exact ⟨xs,events,out,_,n,cert,back,img,rfl⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
