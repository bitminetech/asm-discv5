import Proofs.Discv5ShellReceiveMacOSArm64SingleResponseStage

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

theorem single_poll_stage {poll : SocketPoll mode} {out : PollOutput}
    (h : Active c s) (space : PollSpace c.base c.stop c.exports s c.process)
    (target : WaitTarget c.base s mode) (single : mode = .immediate ∨ mode = .infinite)
    (tls : ∀ i < 272, Apart (c.sp + BitVec.ofNat 64 i) c.process.errnoAddress 4)
    (current : LoadedAt c s l) (area : LoadArea watch c) (socket : SocketArea watch c s)
    (abi : ABICompletion) (native : out.Matches poll) :
    ∃ call r, PollBoundary c.base c.stop c.exports s call c.process ∧
      PollReply poll c.process call r ∧
      let v := afterPoll c.base call poll abi r
      Active c v ∧ SavedFrame s v ∧ Kept s v ∧ EventApart v ∧
        Stage watch c s v l (l.advance c pollImport) 22
          [singleCheck c ((pollSocket s).truncate 32) mode abi out] := by
  obtain ⟨v,act,pc,args,data,boundary,first⟩ :=
    single_setup_stage h target single space.record current area socket
  have middle := single_visit act pc args data first.loaded area abi out
  let call := atPoll c.base c.exports v
  have stack : call.sp = c.sp := boundary.stack.trans h.stack
  have apart (i : Nat) (hi : i < 2) :
      Apart (call.sp + 206 + BitVec.ofNat 64 i) c.process.errnoAddress 4 := by
    rw [stack,BitVec.add_assoc]
    have f := tls (206+i) (by omega)
    rw [BitVec.ofNat_add] at f
    exact f
  have reply : PollReply poll c.process call (singleReply c out v.mem) := by
    have eq : out.apply c.process call = singleReply c out v.mem := by
      rw [PollOutput.apply,stack];rfl
    rw [← eq]
    exact copied_poll c.process call native apart
  obtain ⟨post,saved,kept,event,last⟩ := single_response_stage h space boundary reply abi middle.loaded area
  exact ⟨call,_,boundary,reply,post,saved,kept,event,(first.append middle).append last⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
