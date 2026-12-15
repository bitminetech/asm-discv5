import Proofs.Discv5ShellReceiveMacOSX86QueueVisit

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

structure CopyMap (watch : BitVec 64 → Prop) (s : Cpu) (p : ProcessView) (f : Mem → Mem) : Prop where
  frame : ∀ m, Preserves s p m (f m)
  loader : ∀ (_area : LoadArea watch s p) (writes : ByteEdits), Binding.Supported s.rip (sp s-8) writes →
    ∀ m n, Binding.SameBytes (Binding.overlay writes m) n →
      Binding.SameBytes (Binding.overlay writes (f m)) (f n)

namespace CopyMap

variable {f : Mem → Mem}

theorem identity (s : Cpu) (p : ProcessView) : CopyMap watch s p (fun m => m) :=
  ⟨fun _ => Preserves.refl _ _ _,fun _ _ _ _ _ h => h⟩

theorem errno (s : Cpu) (p : ProcessView) (err : UInt32) : CopyMap watch s p (fun m => setErrno p m err) := by
  refine ⟨fun _ => (Preserves.refl _ _ _).errno _,?_⟩
  intro area writes support m n h
  let v := err.toBitVec.zeroExtend 64
  change Binding.SameBytes (Binding.overlay writes (m.writeN p.errnoAddress v 4))
    (n.writeN p.errnoAddress v 4)
  rw [← Binding.overlay_write _ _ _ _ _ (fun w hw => (area.data _ (.inl (support w hw))).2.2)]
  exact h.writeN _ _ _

theorem store (h : CopyMap watch s p f) (off : Nat) (size : Size) (value : Val)
    (fit : off + size.bytes ≤ 216) :
    CopyMap watch s p (fun m => (f m).writeSize size (sp s+BitVec.ofNat 64 off) value) := by
  refine ⟨fun m => (h.frame m).localWrite off size value fit,?_⟩
  intro area writes support m n pre
  have free : ∀ w ∈ writes, ApartBytes (sp s+BitVec.ofNat 64 off) w.1 size.bytes := by
    intro w hw j hj
    have ok := (area.data _ (.inl (support w hw))).2.1 (off+j) (by omega)
    rwa [BitVec.ofNat_add,← BitVec.add_assoc] at ok
  unfold Mem.writeSize
  rw [← Binding.overlay_write _ _ _ _ _ free]
  exact (h.loader area writes support _ _ pre).writeN _ _ _

end CopyMap

theorem Invocation.copy_visit {f : Mem → Mem} {value : Val}
    (h : Invocation s exports site u arg abi ⟨value,f (pushed s pc u.mem)⟩ xs v)
    (atSite : At s exports u pc) (layout : Layout s p)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p) (copy : CopyMap watch s p f) :
    Visit watch s u exports site arg abi ⟨value,f (pushed s pc u.mem)⟩ v l
      (fun dest reply => Binding.SameReply reply ⟨value,f dest.mem⟩) :=
  h.visit atSite layout current area ((pushed_frame _ _ _ _).trans (copy.frame _))
    (fun writes support _ mem => ⟨rfl,copy.loader area writes support _ _ mem⟩)

end Timer

end Discv5.ShellReceive.MacOS.X86_64
