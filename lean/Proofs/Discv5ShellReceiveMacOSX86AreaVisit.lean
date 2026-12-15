import Proofs.Discv5ShellReceiveMacOSX86AllocateEnter

namespace Discv5.ShellReceive.MacOS.X86_64

variable {watch : BitVec 64 → Prop}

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


theorem Invocation.area_visit (h : Invocation s exports site u arg abi r xs v)
    (atSite : At s exports u pc) (layout : Layout s p)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p)
    {outside : Val → Prop}
    (keep : ∀ j ∈ intelImages, ∀ pending, (pending = true → j.eager = false) →
      Binding.Footprint s.rip j pending outside)
    (native : ∀ a, outside a → r.memory.read a = u.mem.read a)
    {effect : Cpu → Return → Prop}
    (output : ∀ writes, Binding.Supported s.rip (sp s-8) writes →
      ∀ w : Cpu, Binding.SameBytes (Binding.overlay writes (pushed s pc u.mem)) w.mem →
        effect w (Binding.replyWith writes r)) :
    Visit watch s u exports site arg abi r v l effect := by
  have grant := current.site_loaded area site
  have after : LoadedAt s v exports (l.advance s exports site.image) := by
    rw [h.finish]
    exact ⟨current.table.after_call (Binding.table_space _ _ area.stack) site.member
      keep native,current.support_after site⟩
  obtain ⟨front,pos,args,mem,run⟩ := h.physical atSite layout grant
  refine ⟨after,clear_here _ _,_,_,?_,front,pos,args,output _ after.support _ mem,run,
    h.safe_path atSite area.guardCode area.routes,
    service_events (site := site) area.routes⟩
  rw [List.length_cons,Binding.route_length]
  split <;> rfl

end Timer

end Discv5.ShellReceive.MacOS.X86_64
