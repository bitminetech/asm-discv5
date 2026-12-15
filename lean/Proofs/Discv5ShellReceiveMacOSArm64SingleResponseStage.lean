import Proofs.Discv5ShellReceiveMacOSArm64SingleRouteStage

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

theorem single_response_stage {u : State} {poll : SocketPoll mode}
    (h : Active c s) (space : PollSpace c.base c.stop c.exports s c.process)
    (call : PollBoundary c.base c.stop c.exports s u c.process)
    (response : PollReply poll c.process u r) (abi : ABICompletion)
    (current : LoadedAt c (resume u abi r) l) (area : LoadArea watch c) :
    let v := afterPoll c.base u poll abi r
    Active c v ∧ SavedFrame s v ∧ Kept s v ∧ EventApart v ∧
      Stage watch c (resume u abi r) v l l 2 [] := by
  obtain ⟨_,_,_,live,saved,kept,grants,apart,_⟩ := poll_continuation abi space call response
  let v := afterPoll c.base u poll abi r
  have post : Active c v := by
    apply h.replace saved.1 kept live
    rw [show c.sp = v.sp from (saved.1.trans h.stack).symm,
      show c.event = v.readReg64 (.gpr 21) from (kept.event.trans h.event).symm]
    exact grants
  obtain ⟨pc,sp,_,_,running,args⟩ := poll_resume call.active call.link abi r
  have active : Active c (resume u abi r) :=
    h.replace (sp.trans call.stack) (call.args.trans args) running post.loans
  have stage := single_route_stage active pc current area
  let z := resume u abi r
  have low : z.readReg .W32 .x0 = pollWord r.value := by
    change ((z.readReg64 .x0).truncate 32).zeroExtend 64 = _
    rfl
  have branch : (if (z.readReg .W32 .x0).getLsbD 31 then 209
      else if z.readReg .W32 .x0 = 0 then 178 else 180) = pollDest poll := by
    rw [low]
    have spec := response.result
    cases poll <;> simp only at spec
    all_goals first | contradiction | rw [spec.1];simp only [pollDest];decide +kernel
  dsimp only at stage
  unfold z at branch
  rw [branch] at stage
  exact ⟨post,saved,kept,apart,stage⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
