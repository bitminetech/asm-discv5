import Proofs.Discv5ShellReceiveMacOSX86NestedLoader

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


open Binding (Clear Footprint SlotMemory)

theorem LoadedAt.lower (h : LoadedAt s u exports l) (a : LoadArea watch s p) (room : NestedArea s)
    {i : Image UInt8} (member : i ∈ intelImages) :
    SlotMemory s.rip (sp s-8-16) l.binder (exports i.symbol) i
      (Binding.overlay l.writes u.mem) (l.flags i.pointerSlot) := by
  have old := h.table i member
  have lazySlot := fun lazy => (old.mapping lazy).lazySlot
  have separate := room i member _ lazySlot
  refine ⟨old.executable,old.pointer,old.mapping,old.target,?_,?_,?_⟩
  · exact fun lazy => ⟨fun q b ins site j hj => (separate.code lazy q b ins site j hj).2,
      fun j hj => (separate.binderSlot lazy j hj).2⟩
  · exact fun lazy => ⟨fun q b ins site j hj => (separate.code lazy q b ins site j hj).1,
      fun j hj => (separate.binderSlot lazy j hj).1⟩
  exact fun _ j hj k hk eq => ((a.stack i member _ lazySlot).pointer k hk).1 j hj eq.symm

theorem LoadArea.nested_clear (a : LoadArea watch s p) (l : Loader) (exports : String → Val)
    {i : Image UInt8} (member : i ∈ intelImages)
    (lazy : l.flags i.pointerSlot = true → i.eager = false) :
    ∀ w ∈ (l.nested s exports i).writes, Clear (sp s-8) w.1 := by
  intro w m
  rcases List.mem_append.mp m with first | rest
  · exact (Binding.trim_mem first).2
  rcases Binding.binding_writes_mem member _ _ lazy w rest with ⟨j,mj,_,k,hk,addr⟩ | lower
  · rw [addr]
    exact (a.stack j mj false (by simp)).pointer k hk
  have sep : ∀ x y : Fin 8,
      -16 + (-8 + BitVec.ofNat 64 x.val) ≠ -16 + BitVec.ofNat 64 y.val ∧
      -16 + (-8 + BitVec.ofNat 64 x.val) ≠ -8 + BitVec.ofNat 64 y.val ∧
      -16 + (-16 + BitVec.ofNat 64 x.val) ≠ -16 + BitVec.ofNat 64 y.val ∧
      -16 + (-16 + BitVec.ofNat 64 x.val) ≠ -8 + BitVec.ofNat 64 y.val := by decide +kernel
  rcases lower with ⟨k,hk,eq⟩ | ⟨k,hk,eq⟩ <;> constructor <;> intro j hj other
  all_goals
    have bad := eq.symm.trans other
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.add_right_inj] at bad
    have facts := sep ⟨k,hk⟩ ⟨j,hj⟩
    simp only [ne_eq,BitVec.add_right_inj] at facts
  · exact facts.1 bad
  · exact facts.2.1 bad
  · exact facts.2.2.1 bad
  exact facts.2.2.2 bad

end Timer

end Discv5.ShellReceive.MacOS.X86_64
