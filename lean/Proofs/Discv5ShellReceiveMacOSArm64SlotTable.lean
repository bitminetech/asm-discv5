import Proofs.Discv5ShellReceiveMacOSArm64PhysicalCall
import Proofs.Discv5ShellReceiveMacOSSharedSlots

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

open Discv5.Zero.ARM64 (Within)
open Discv5.Bucket.ARM64 (write64_outside read64_write64 write64_bytes write_bytes_preserves_read)
open Discv5.ENREndpoint.ARM64 (read32_same)

namespace Binding

variable {slide stack binder : Address} {exports : String → Address}
    {s t : State} {flags : Pending} {i j : Image (BitVec 32)} {edits : ByteEdits}

def Table (slide stack binder : Address) (exports : String → Address)
    (s : State) (flags : Pending) :=
  ∀ j ∈ armImages, SlotMemory slide stack binder (exports j.symbol) j s (flags j.pointerSlot)

def Untouched (slide stack : Address) (i : Image (BitVec 32)) (z : Address) :=
  ¬Within (i.pointerSlot+slide) 8 z ∧ ¬Within (stack-16+8) 8 z ∧ ¬Within (stack-16) 8 z

structure TableSpace (slide stack : Address) : Prop where
  stub : ∀ i ∈ armImages, ∀ j ∈ armImages, ∀ k : Fin 3,
    Cover (Untouched slide stack i) (j.trampoline + BitVec.ofNat 64 (4*k.val) + slide) 4
  rest : ∀ i ∈ armImages, ∀ j ∈ armImages, i.pointerSlot ≠ j.pointerSlot →
    ∀ pending, (pending = true → j.eager = false) →
      Footprint slide j pending (Untouched slide stack i)

theorem Table.move {keep : Address → Prop} (h : Table slide stack binder exports s flags)
    (space : ∀ j ∈ armImages, Footprint slide j (flags j.pointerSlot) keep)
    (same : ∀ z, keep z → t.mem.cells z = s.mem.cells z)
    (perm : ∀ test p n, t.mem.allPerm test p n = s.mem.allPerm test p n) :
    Table slide stack binder exports t flags := fun j m => (h j m).move (space j m) same perm

theorem Table.publish {scratch : Address} (h : Table slide stack binder exports s flags)
    (space : TableSpace slide scratch) (member : i ∈ armImages)
    (same : ∀ z, Untouched slide scratch i z → t.mem.cells z = s.mem.cells z)
    (perm : ∀ test p n, t.mem.allPerm test p n = s.mem.allPerm test p n)
    (read : ∀ p n, s.mem.canRead p n = true → t.mem.canRead p n = true)
    (updated : t.mem.read64 (i.pointerSlot+slide) = exports i.symbol) :
    Table slide stack binder exports t (clearSlot flags i.pointerSlot) := by
  intro j m
  have old := h j m
  unfold clearSlot
  split
  · rename_i eq
    have name := (arm_shared j m i member eq).1
    refine ⟨?_,⟨read _ _ old.pointer.1,?_⟩,by simp,by simp,by simp,by simp⟩
    · intro k
      have ins := old.executable k
      exact ⟨ins.1,(perm _ _ _).trans ins.2.1,
        (read32_same _ (fun n hn => same _ (space.stub i member j m k n hn))).trans ins.2.2⟩
    rw [eq,name]
    exact updated
  · rename_i ne
    exact old.move (space.rest i member j m (Ne.symm ne) _ (fun lazy => (old.mapping lazy).lazySlot)) same perm

theorem Table.step {scratch : Address}
    (h : Table slide stack binder exports (changeBytes edits s) flags)
    (space : TableSpace slide scratch) (member : i ∈ armImages) :
    let writes := edits ++ bindingWrites slide scratch (exports i.symbol) i (flags i.pointerSlot)
    Table slide stack binder exports (changeBytes writes s) (clearSlot flags i.pointerSlot) := by
  cases eq : flags i.pointerSlot with
  | false =>
    simp only [bindingWrites,Bool.false_eq_true,if_false,List.append_nil,clear_done eq]
    exact h
  | true =>
    apply h.publish space member
    · intro a free
      simp only [edited_memory,bindingWrites,if_true,overlay_append,overlay_word]
      rw [write64_outside _ _ _ _ free.1,write64_outside _ _ _ _ free.2.1,
        write64_outside _ _ _ _ free.2.2]
    · intro test p n
      rw [changed_perm,changed_perm]
    · intro p n grant
      rw [edited_memory] at grant
      simp only [edited_memory,bindingWrites,if_true,overlay_append,overlay_word,write64_bytes]
      exact write_bytes_preserves_read _ _ _ _ _ (write_bytes_preserves_read _ _ _ _ _
        (write_bytes_preserves_read _ _ _ _ _ grant))
    simp only [edited_memory,bindingWrites,if_true,overlay_append,overlay_word,read64_write64]

end Binding

end Discv5.ShellReceive.MacOS.ARM64
