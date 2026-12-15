import Proofs.Discv5ShellReceiveMacOSArm64SafeImport
import Proofs.Discv5ShellReceiveMacOSArm64LoadedAt
import Proofs.Discv5ShellReceiveMacOSArm64CallAccess
import Proofs.Discv5ShellReceiveMacOSArm64InvocationTrace

namespace Discv5.ShellReceive.MacOS.ARM64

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


variable {watch : Address → Prop} {pending : Bool} {edits : ByteEdits}

theorem Invocation.safe_path (h : Invocation c site s arg abi r tr t)
    (active : Active c s)
    (code : ∀ a, watch a → ∀ j : Slot, Apart a (sitePC c.base j.val) 4)
    (sep : ImportSeparation watch c.base c.sp) :
    let i := site.image
    let stub := changeBytes edits (Service.branch site c.base s)
    let path := observe (invocationInstruction i) s :: Binding.route c.base i stub pending
    ∀ o ∈ path, SafeAccess watch o := by
  intro i stub path o m
  rcases List.mem_cons.mp m with rfl | member
  · rw [invocation_no_data,h.start]
    intro a ha
    exact ⟨code _ ha ⟨n,site.fits⟩,by simp,by simp⟩
  have pos : stub.sp = c.sp :=
    ByteEdits.preserve (put := patch) (P := fun v : State => v.sp = c.sp)
      (h.run.stack.trans active.stack) (fun _ eq _ _ => eq)
  exact safe_route (fun a ha => sep.ordinary a ha _ site.member) pos _ member

theorem service_events (sep : ImportSeparation watch c.base c.sp) :
    ∀ e ∈ Binding.events site.image (c.sp-16) pending ++
      [.inl (.native op arg c.sp (sitePC c.base (n+1)) abi r)],
      SafeBoundary watch c.base e := by
  intro e mem
  rcases List.mem_append.mp mem with first | last
  · exact safe_resolve (fun a ha => sep.ordinary a ha _ site.member) _ first
  obtain rfl := List.mem_singleton.mp last
  exact fun _ _ => trivial

end Timer

end Discv5.ShellReceive.MacOS.ARM64
