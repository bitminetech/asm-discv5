import Proofs.Discv5ShellReceiveMacOSX86SafeImport
import Proofs.Discv5ShellReceiveMacOSX86LoadedAt
import Proofs.Discv5ShellReceiveMacOSX86CallAccess
import Proofs.Discv5ShellReceiveMacOSX86InvocationTrace

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

namespace Timer

variable {pc : Nat} {op : Service} {site : Site pc op} {arg : NativeRequest}
    {abi : NativeVolatile} {r : Return} {l : Loader} {p : ProcessView}

open Discv5.ShellReceive.MacOSQueue (Queue CancelState)


variable {watch : Val → Prop} {pending : Bool} {edits : ByteEdits}

theorem Invocation.safe_path (h : Invocation s exports site u arg abi r xs v)
    (atSite : At s exports u pc)
    (code : ∀ a, watch a → Binding.CodeApart a s.rip linkedBody.length)
    (sep : ImportSeparation watch s.rip (sp s-8)) :
    let i := site.image
    let stub := changeBytes edits (beforeService i u)
    let path := observe u (importedCall i) :: Binding.route s.rip i stub pending
    ∀ o ∈ path, SafeAccess watch o := by
  intro i stub path o m
  rcases List.mem_cons.mp m with rfl | member
  · have bound := (slot_geometry (importSlot site.image site.member)).2.1
    obtain ⟨ins,pos⟩ := import_instruction site.image site.member
    rw [pos,site.offsetPC,ins] at bound
    rw [invocation_access,atSite.site,atSite.stack]
    intro a ha
    refine ⟨(code _ ha).slice pc 5 bound,by simp [ReadOutside],?_⟩
    intro p n eq
    split at eq
    · contradiction
    cases eq
    exact sep.link _ ha
  have pos : stub.regs.rsp = sp s-8 :=
    ByteEdits.preserve (put := patch) (P := fun v : Cpu => v.regs.rsp = sp s-8)
      h.call.stack (fun _ eq _ _ => eq)
  exact safe_route (fun a ha => sep.ordinary a ha _ site.member) pos _ member

theorem service_events (sep : ImportSeparation watch s.rip (sp s-8)) :
    ∀ e ∈ Binding.events site.image ((sp s-8)-16) pending ++
      [.inl (.native op arg (sp s-8) (s.rip+BitVec.ofNat 64 (pc+5)) abi r)],
      SafeBoundary watch s.rip e := by
  intro e mem
  rcases List.mem_append.mp mem with first | last
  · exact safe_resolve (fun a ha => sep.ordinary a ha _ site.member) _ first
  obtain rfl := List.mem_singleton.mp last
  exact fun a ha => ⟨sep.link _ ha,fun _ => sep.extra _ ha⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
