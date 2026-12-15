import Proofs.Discv5ShellReceiveMacOSArm64SenderArgsStage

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


open Discv5.ShellEndpoint.ARM64 (input output continuation)

theorem sender_child_stage (h : Active c s) (pc : s.pc = sitePC c.base 189)
    (ok : (s.readReg64 .x0).getLsbD 63 = false)
    (current : LoadedAt c s l) (area : LoadArea watch c) :
    let v := senderChild c.base s
    v.pc = LocalCall.target c.base .endpoint ∧ continuation v = LocalCall.link c.base .endpoint ∧
      Action.endpoint (input v) (output v) v.sp = endpointAction c ∧
      Stage watch c s v l l 5 [] := by
  have sign := receive_sign_stage h pc current area
  simp only [ok,Bool.false_eq_true,if_false] at sign
  have fall : s.setPC (sitePC c.base 190) = s.advancePC :=
    congrArg s.setPC (advance pc).symm
  rw [fall] at sign
  have args := sender_args_stage sign.1 (advance pc) sign.2.loaded area
  obtain ⟨callPC,memory,running,sp,arg₀,arg₁,_,_⟩ := sender_call_state c.base s pc
  obtain ⟨run,code,link,stack,mem,_,x₀,x₁⟩ :=
    local_call .endpoint c.base c.stop (senderCallState c.base s) callPC (running.trans h.live)
      (callPC ▸ h.loans.idle.outside LocalCall.endpoint.slot) (memory ▸ h.loans.idle.image)
  have last : Stage watch c (senderCallState c.base s) (senderChild c.base s) l l 1 [] := by
    apply Stage.silent run args.loaded area mem rfl
    intro o m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨rfl,rfl⟩
  refine ⟨code,link,?_,(sign.2.append args).append last⟩
  have source : input (senderChild c.base s) = c.sp + 64 := by rw [← h.stack];exact x₀.trans arg₀
  have target : output (senderChild c.base s) = c.event + 16 := by rw [← h.event];exact x₁.trans arg₁
  rw [source,target]
  exact congrArg (Action.endpoint _ _) (stack.trans (sp.trans h.stack))

end Timer

end Discv5.ShellReceive.MacOS.ARM64
