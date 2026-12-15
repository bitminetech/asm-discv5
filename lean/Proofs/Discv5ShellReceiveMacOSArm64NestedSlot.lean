import Proofs.Discv5ShellReceiveMacOSArm64NestedLoader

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


open Binding (Clear Footprint SlotMemory)
open Discv5.Zero.ARM64 (Within)

structure NestedWrite (c : Context) (m : Memory) : Prop where
  left : m.canWrite (c.sp-16-16) 8 = true
  right : m.canWrite (c.sp-16-16+8) 8 = true

theorem NestedWrite.keep {m n : Memory} {allowed : Address → Prop}
    (h : NestedWrite c m) (chg : Changes allowed m n) : NestedWrite c n :=
  ⟨(chg.writable _ _).trans h.left,(chg.writable _ _).trans h.right⟩

theorem LoadedAt.lower (h : LoadedAt c s l) (room : NestedArea c) (write : NestedWrite c s.mem)
    (pos : s.sp = c.sp-16) (aligned : s.spAligned = true)
    {i : Image (BitVec 32)} (member : i ∈ armImages) :
    SlotMemory (c.base-Linked.base) (c.sp-16) l.binder (c.exports i.symbol) i
      (changeBytes l.writes s) (l.flags i.pointerSlot) := by
  have old := h.table i member
  refine ⟨old.executable,old.pointer,old.mapping,old.writable,old.literal,?_⟩
  intro lazy
  have area := old.area lazy
  have separate := room i member _ (fun h => (old.mapping h).lazySlot)
  refine ⟨?_,?_,?_,fun p w hw j hj => (separate.code lazy p w hw j hj).2,
    fun p w hw j hj => (separate.code lazy p w hw j hj).1,area.readable,area.pointer,
    fun j hj => (separate.binderSlot lazy j hj).2,fun j hj => (separate.binderSlot lazy j hj).1⟩
  · unfold State.spAligned at aligned
    rw [pos] at aligned
    exact aligned
  · exact (changed_perm _ _ _ _ _).trans write.left
  exact (changed_perm _ _ _ _ _).trans write.right

theorem LoadArea.nested_clear (a : LoadArea watch c) (l : Loader)
    {i : Image (BitVec 32)} (member : i ∈ armImages)
    (lazy : l.flags i.pointerSlot = true → i.eager = false) :
    ∀ w ∈ (l.nested c i).writes, Clear c.sp w.1 := by
  intro w m
  rcases List.mem_append.mp m with first | rest
  · exact (Binding.trim_mem first).2
  rcases Binding.binding_writes_mem member _ _ lazy w rest with ⟨j,mj,_,k,hk,addr⟩ | lower
  · rw [addr]
    exact (a.stack j mj false (by simp)).pointer k hk
  have sep : ∀ x y : Fin 8,
      -16 + (-16 + BitVec.ofNat 64 x.val) ≠ -16 + (8 + BitVec.ofNat 64 y.val) ∧
      -16 + (-16 + BitVec.ofNat 64 x.val) ≠ -16 + BitVec.ofNat 64 y.val ∧
      -16 + (-16 + (8 + BitVec.ofNat 64 x.val)) ≠ -16 + (8 + BitVec.ofNat 64 y.val) ∧
      -16 + (-16 + (8 + BitVec.ofNat 64 x.val)) ≠ -16 + BitVec.ofNat 64 y.val := by decide +kernel
  rcases lower with ⟨k,hk,eq⟩ | ⟨k,hk,eq⟩ <;> constructor <;> rintro ⟨j,hj,other⟩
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

end Discv5.ShellReceive.MacOS.ARM64
