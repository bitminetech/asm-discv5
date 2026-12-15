import Proofs.Discv5ShellReceiveMacOSX86PhysicalCall
import Proofs.Discv5ShellReceiveMacOSSharedSlots

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports
open Discv5.Bucket.X86_64 (writeN_outside read_write_word read_word_unchanged)

namespace Binding

variable {stack binder : Val} {m n : Mem} {flags : Pending}
    {i j : Image UInt8} {edits : ByteEdits}

def Table (base stack binder : Val) (exports : String → Val) (m : Mem) (flags : Pending) :=
  ∀ j ∈ intelImages, SlotMemory base stack binder (exports j.symbol) j m (flags j.pointerSlot)

def Untouched (base stack : Val) (i : Image UInt8) (z : Val) :=
  WordApart (rebaseAddress base i.pointerSlot) z ∧
    WordApart (stack-16) z ∧ WordApart (stack-8) z

structure TableSpace (base stack : Val) : Prop where
  stub : ∀ i ∈ intelImages, ∀ j ∈ intelImages,
    ∀ k < j.trampolineCode.length, Untouched base stack i (rebaseAddress base j.trampoline + BitVec.ofNat 64 k)
  rest : ∀ i ∈ intelImages, ∀ j ∈ intelImages, i.pointerSlot ≠ j.pointerSlot →
    ∀ pending, (pending = true → j.eager = false) →
      Footprint base j pending (Untouched base stack i)

theorem Table.move {keep : Val → Prop} (h : Table base stack binder exports m flags)
    (space : ∀ j ∈ intelImages, Footprint base j (flags j.pointerSlot) keep)
    (same : ∀ z, keep z → n.read z = m.read z) :
    Table base stack binder exports n flags := fun j hj => (h j hj).move (space j hj) same

theorem Table.publish {scratch : Val} (h : Table base stack binder exports m flags)
    (space : TableSpace base scratch) (member : i ∈ intelImages)
    (same : ∀ z, Untouched base scratch i z → n.read z = m.read z)
    (updated : n.readSize .q (rebaseAddress base i.pointerSlot) = exports i.symbol) :
    Table base stack binder exports n (clearSlot flags i.pointerSlot) := by
  intro j hj
  have old := h j hj
  unfold clearSlot
  split
  · rename_i eq
    have name := (intel_shared j hj i member eq).1
    refine ⟨fun k hk => (same _ (space.stub i member j hj k hk)).trans (old.executable k hk),
      ?_,by simp,by simp,by simp,by simp,by simp⟩
    rw [eq,name]
    exact updated
  · rename_i ne
    exact old.move (space.rest i member j hj (Ne.symm ne) _ (fun lazy => (old.mapping lazy).lazySlot)) same

theorem Table.step {scratch : Val} (h : Table base stack binder exports (overlay edits m) flags)
    (space : TableSpace base scratch) (member : i ∈ intelImages) :
    let writes := edits ++ bindingWrites base scratch (exports i.symbol) i (flags i.pointerSlot)
    Table base stack binder exports (overlay writes m) (clearSlot flags i.pointerSlot) := by
  cases eq : flags i.pointerSlot with
  | false =>
    simp only [bindingWrites,Bool.false_eq_true,if_false,List.append_nil,clear_done eq]
    exact h
  | true =>
    let first := (overlay edits m).writeN (scratch-8) (BitVec.ofNat 64 i.bindIndex) 8
    let second := first.writeN (scratch-16) (rebaseAddress base intelCookie) 8
    let last := second.writeN (rebaseAddress base i.pointerSlot) (exports i.symbol) 8
    let writes := edits ++ bindingWrites base scratch (exports i.symbol) i true
    have cells : SameBytes (overlay writes m) last := by
      simp only [writes,bindingWrites,if_true,overlay_append]
      apply SameBytes.stored
      apply SameBytes.stored
      apply SameBytes.stored
      exact fun _ => rfl
    apply h.publish space member
    · intro a free
      exact (cells a).trans ((writeN_outside _ _ _ _ 8 free.1).trans
        ((writeN_outside _ _ _ _ 8 free.2.1).trans (writeN_outside _ _ _ _ 8 free.2.2)))
    exact (read_word_unchanged _ (fun _ _ => cells _)).trans (read_write_word _ _ _)

end Binding

end Discv5.ShellReceive.MacOS.X86_64
