import Proofs.Discv5ShellReceiveMacOSX86EndpointChanges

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


def endpointAction (s : Cpu) : Action :=
  .endpoint (sp s+16) (s.regs.rdx+16) (sp s-8)

def endpointCheck (s : Cpu) : Contract :=
  fun _ act => act = endpointAction s

def ChildArea (watch : Val → Prop) (s : Cpu) :=
  ∀ a, (Binding.LoaderByte s.rip (sp s-8) a ∨ watch a) → (endpointAction s).apart s.rip a

theorem endpoint_stage (current : LoadedAt s u exports l) (after : LoadedAt s v exports l)
    (child : ChildArea watch s) (run : Perform s.rip exports u (endpointAction s) xs v)
    (bound : xs.length ≤ 28) :
    Stage watch s exports u v l l 28 [endpointCheck s] := by
  have path := endpoint_changes (s := s) (edits := l.writes) run
    (fun w m => child _ (.inl (current.support w m)))
  exact ⟨rfl,after,xs,_,bound,⟨.child (a := endpointAction s) rfl path,
    fun o m a ha => run.access (child a (.inr ha)) o m,by
      intro e mem a ha
      obtain rfl := List.mem_singleton.mp mem
      exact child a (.inr ha)⟩⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
