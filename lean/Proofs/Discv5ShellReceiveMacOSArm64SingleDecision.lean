import Proofs.Discv5ShellReceiveMacOSArm64SingleTail
import Proofs.Discv5ShellReceiveMacOSArm64DatagramPhysical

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

variable {api : Address} {exports : String → Address} {p : ProcessView}
    {samples : ClockSamples} {trace : Trace} {actions : List Action}
    {poll : SocketPoll (samples.wait s)} {out : PollOutput}

def SocketBytes (watch : Address → Prop) (s : State) :=
  ∀ a, (Binding.LoaderByte (s.pc-Linked.base) (savedBase s) a ∨ watch a) → Apart a (s.readReg64 .x0) 8

theorem single_decision {w : State} (e : WaitLoans s api exports p)
    (pre : BeforeImport s exports api samples trace w)
    (current : LoadedAt (context s exports p) (afterScale s w samples) l)
    (area : LoadArea watch (context s exports p)) (socket : SocketBytes watch s) (b : Buffers s p req) :
    let c := context s exports p
    ∃ u j checks, GuardChoice c samples l j checks ∧ AtWait s u samples ∧
      Active c u ∧ PollSpace c.base c.stop exports u p ∧ WaitTarget s.pc u (samples.wait s) ∧
      SocketArea watch c u ∧ pollSocket u = s.mem.read64 (s.readReg64 .x0) ∧
      Stage watch c (afterScale s w samples) u l j 39 checks := by
  obtain ⟨start,u,front,_,target,live,space,saved,ctx,due,event,writes⟩ := start_run e samples
  have header : AtWait s u samples := ⟨saved,ctx,due,event,writes⟩
  have stack : u.sp = savedBase s := saved.1
  have active : Active (context s exports p) u := by
    refine ⟨?_,live,stack,event,space.record.aligned,e.slide⟩
    have value := space.input
    rw [stack,event] at value
    exact value
  obtain ⟨j,checks,choice,first⟩ := decision_stage front pre active current area
  refine ⟨u,j,checks,choice,header,active,space,target,?_,?_,first⟩
  · intro a m
    rw [ctx]
    exact socket a m
  · unfold pollSocket
    rw [ctx]
    exact same_word (fun i hi => (wait_changes p header).cells _ (b.context i hi))

end Timer

end Discv5.ShellReceive.MacOS.ARM64
