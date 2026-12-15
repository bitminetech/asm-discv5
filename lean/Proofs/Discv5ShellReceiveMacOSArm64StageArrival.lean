import Proofs.Discv5ShellReceiveMacOSArm64SingleArrival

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


theorem Stage.arrive {limit : Nat}
    (setup : Stage watch c s t l l limit []) (area : LoadArea watch c)
    (h : Active c t) (pc : t.pc = sitePC c.base n) (site : Service.Site n op)
    (args : request op t = arg) (abi : ABICompletion) :
    ∃ xs dest, xs.length ≤ limit + 12 ∧ dest.pc = c.exports op.symbol ∧
      request op dest = arg ∧ dest.mem = Binding.overlay (l.advance c site.image).writes t.mem ∧
      Binding.Run c.base c.stop l.binder c.exports (changeBytes l.writes s) xs
        (l.events c site.image) dest ∧
      (∀ o ∈ xs, SafeAccess watch o) ∧
      (∀ e ∈ l.events c site.image, SafeBoundary watch c.base e) := by
  obtain ⟨_,_,_,call,_⟩ := invoke site h pc _ args abi ⟨0,t.mem⟩
  obtain ⟨front,enter,req,mem,_⟩ := call.physical h (setup.loaded.site_loaded area site)
  obtain ⟨lead,events,m,cert⟩ := setup.path
  have empty := cert.certificate.empty rfl
  subst events
  refine ⟨lead ++ _,_,?_,enter,req,mem,cert.run.append front,?_,?_⟩
  · rw [List.length_append,List.length_cons,Binding.route_length]
    split <;> omega
  · intro o ho
    rcases List.mem_append.mp ho with lead | stub
    · exact cert.readsWrites o lead
    exact call.safe_path h area.guardCode area.routes o stub
  · exact safe_resolve (fun a ha => area.routes.ordinary a ha _ site.member)

end Timer

end Discv5.ShellReceive.MacOS.ARM64
