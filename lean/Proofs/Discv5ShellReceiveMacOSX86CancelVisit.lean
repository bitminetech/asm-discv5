import Proofs.Discv5ShellReceiveMacOSX86Visit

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

open Discv5.ShellReceive.MacOSQueue (CancelState)

theorem Invocation.cancel_visit {site : Site pc .cancellationState}
    {old : CancelState} {mode : UInt32} {ptr : Val}
    (h : Invocation s exports site u (.cancelState mode ptr) abi
      (setCancelReturn p (pushed s pc u.mem) ptr (cancelWord old)) xs v)
    (atSite : At s exports u pc) (layout : Layout s p)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p)
    (pointer : ptr = 0 ∨ ptr = sp s+168) :
    Visit watch s u exports site (.cancelState mode ptr) abi
      (setCancelReturn p (pushed s pc u.mem) ptr (cancelWord old)) v l
      (fun dest reply => Binding.SameReply reply (setCancelReturn p dest.mem ptr (cancelWord old))) := by
  apply h.visit atSite layout current area
  · unfold setCancelReturn
    split
    · exact pushed_frame s pc u.mem p
    · rename_i ne
      rw [pointer.resolve_left ne]
      exact (pushed_frame s pc u.mem p).localWrite 168 .d _ (by decide)
  intro writes supported dest mem
  by_cases null : ptr = 0
  · rw [null]
    exact ⟨rfl,mem⟩
  rw [pointer.resolve_left null]
  refine Binding.cancel_reply _ _ _ _ ?_ mem
  intro w m j hj
  have same := (area.data w.1 (.inl (supported w m))).2.1 (168+j) (by omega)
  rwa [BitVec.ofNat_add,← BitVec.add_assoc] at same

theorem Invocation.fixed_visit {value : Val}
    (h : Invocation s exports site u arg abi ⟨value,pushed s pc u.mem⟩ xs v)
    (atSite : At s exports u pc) (layout : Layout s p)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p) :
    Visit watch s u exports site arg abi ⟨value,pushed s pc u.mem⟩ v l
      (fun dest reply => reply.value = value ∧ Binding.SameBytes reply.memory dest.mem) :=
  h.visit atSite layout current area (pushed_frame _ _ _ _) (fun _ _ _ mem => ⟨rfl,mem⟩)

end Timer

end Discv5.ShellReceive.MacOS.X86_64
