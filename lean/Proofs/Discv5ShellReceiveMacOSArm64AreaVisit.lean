import Proofs.Discv5ShellReceiveMacOSArm64AllocateEnter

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


theorem Invocation.area_visit (h : Invocation c site s arg abi r tr t) (active : Active c s)
    (current : LoadedAt c s l) (area : LoadArea watch c)
    {allowed : Address → Prop}
    (keep : ∀ j ∈ armImages, ∀ pending, (pending = true → j.eager = false) →
      Binding.Footprint (c.base-Linked.base) j pending (fun a => ¬ allowed a))
    (native : Changes allowed s.mem r.memory)
    {effect : State → ServiceReturn → Prop}
    (output : ∀ writes, Binding.Supported (c.base-Linked.base) c.sp writes →
      ∀ u : State, u.mem = Binding.overlay writes s.mem → effect u (Binding.replyWith writes r)) :
    Visit watch c site s arg abi r t l effect := by
  have grant := current.site_loaded area site
  have after : LoadedAt c t (l.advance c site.image) := by
    rw [h.finish]
    exact ⟨current.table.after_call (Binding.table_space _ _ area.stack) site.member
      keep native,current.support_after site⟩
  obtain ⟨front,pc,args,mem,run⟩ := h.physical active grant
  refine ⟨after,clear_here _ _,_,_,?_,front,pc,args,output _ after.support _ mem,run,
    h.safe_path active area.guardCode area.routes,
    service_events (site := site) area.routes⟩
  rw [List.length_cons,Binding.route_length]
  split <;> rfl

end Timer

end Discv5.ShellReceive.MacOS.ARM64
