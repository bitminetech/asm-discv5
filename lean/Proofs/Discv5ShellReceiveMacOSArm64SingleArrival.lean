import Proofs.Discv5ShellReceiveMacOSArm64SinglePhysical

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

theorem single_arrival (h : Active c s) (target : WaitTarget c.base s mode)
    (single : mode = .immediate ∨ mode = .infinite) (grant : RecordLoans c.base s)
    (current : LoadedAt c s l) (area : LoadArea watch c) (socket : SocketArea watch c s)
    (abi : ABICompletion) :
    ∃ xs dest, xs.length ≤ 20 ∧ dest.pc = c.exports (NativeService.common .poll).symbol ∧
      request (.common .poll) dest = pollRequest c.sp mode ∧
      pollRecord c ((pollSocket s).truncate 32) dest.mem ∧
      Binding.Run c.base c.stop l.binder c.exports (changeBytes l.writes s) xs
        (l.events c pollImport) dest ∧
      (∀ o ∈ xs, SafeAccess watch o) ∧
      (∀ e ∈ l.events c pollImport, SafeBoundary watch c.base e) := by
  obtain ⟨v,active,pc,args,data,_,setup⟩ := single_setup_stage h target single grant current area socket
  obtain ⟨_,_,_,call,_⟩ := invoke singleSite active pc _ args abi ⟨0,v.mem⟩
  obtain ⟨front,enter,arg,mem,_⟩ := call.physical active (setup.loaded.site_loaded area singleSite)
  obtain ⟨lead,events,n,cert⟩ := setup.path
  have empty := cert.certificate.empty rfl
  subst events
  refine ⟨lead ++ _,_,?_,enter,arg,?_,cert.run.append front,?_,?_⟩
  · rw [List.length_append,List.length_cons,Binding.route_length]
    split <;> omega
  · rw [mem]
    exact record_edited area (setup.loaded.support_after singleSite) data
  · intro o ho
    rcases List.mem_append.mp ho with lead | stub
    · exact cert.readsWrites o lead
    exact call.safe_path active area.guardCode area.routes o stub
  · exact safe_resolve (fun a ha => area.routes.ordinary a ha _ singleSite.member)

end Timer

end Discv5.ShellReceive.MacOS.ARM64
