import Proofs.Discv5ShellReceiveMacOSX86CancelVisit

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

theorem Invocation.errno_visit {value : Val} {err : UInt32}
    (h : Invocation s exports site u arg abi ⟨value,setErrno p (pushed s pc u.mem) err⟩ xs v)
    (atSite : At s exports u pc) (layout : Layout s p)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p) :
    Visit watch s u exports site arg abi ⟨value,setErrno p (pushed s pc u.mem) err⟩ v l
      (fun dest reply => Binding.SameReply reply ⟨value,setErrno p dest.mem err⟩) := by
  apply h.visit atSite layout current area ((pushed_frame _ _ _ _).errno err)
  intro writes supported dest mem
  refine ⟨rfl,?_⟩
  let value := err.toBitVec.zeroExtend 64
  change Binding.SameBytes (Binding.overlay writes ((pushed s pc u.mem).writeN p.errnoAddress value 4))
    (dest.mem.writeN p.errnoAddress value 4)
  rw [← Binding.overlay_write _ _ _ _ _ (fun w m => (area.data _ (.inl (supported w m))).2.2)]
  exact mem.writeN _ _ _

theorem Invocation.open_visit {out : QueueOutput}
    (h : Invocation s exports Site.openQueue u .queue abi (queueReturn s u p out) xs v)
    (atSite : At s exports u 85) (layout : Layout s p)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p) :
    Visit watch s u exports Site.openQueue .queue abi (queueReturn s u p out) v l
      (fun dest reply => Binding.SameReply reply ⟨out.value,setErrno p dest.mem out.errno⟩) :=
  Invocation.errno_visit (value := out.value) (err := out.errno) h atSite layout current area

theorem Invocation.thread_visit
    (h : Invocation s exports Site.thread u .self abi (threadReply s u p) xs v)
    (atSite : At s exports u 105) (layout : Layout s p)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p) :
    Visit watch s u exports Site.thread .self abi (threadReply s u p) v l
      (fun dest reply => reply.value = p.thread ∧ Binding.SameBytes reply.memory dest.mem) :=
  h.fixed_visit atSite layout current area

theorem Invocation.lookup_visit {lookup : Site pc .errnoPointer}
    (h : Invocation s exports lookup u .errno abi (lookupReply s u pc p) xs v)
    (atSite : At s exports u pc) (layout : Layout s p)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p) :
    Visit watch s u exports lookup .errno abi (lookupReply s u pc p) v l
      (fun dest reply => reply.value = p.errnoAddress ∧ Binding.SameBytes reply.memory dest.mem) :=
  h.fixed_visit atSite layout current area

end Timer

end Discv5.ShellReceive.MacOS.X86_64
