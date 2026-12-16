import ImportedProofs.Discv5SendMessage.Vault

namespace Discv5.SendMessage
open Crypto.Baseline (Address Region)
open Arm64 (Memory)
open PacketEncode (Bytes SameBytes)
open Layout (atOffset)

variable {l : Layout} {i : Input} {r m n t : Memory} {code : Address → Prop}
    {off size j : Nat} {d : DrawSite} {x : Word}

/-- The wrapper's call instructions can write return words. SessionFind
    also borrows a stack, but neither can change these three data areas. -/
structure DataSame (l : Layout) (m n : Memory) : Prop where
  state : SameBytes m n l.stateArea
  scratch : SameBytes m n l.scratch
  actions : SameBytes m n l.actions

theorem DataSame.refl (v : l.Valid i) (m : Memory) : DataSame l m m :=
  ⟨.refl _ v.state.1,.refl _ v.scratch.1,.refl _ v.actions.1⟩

theorem DataSame.trans (a : DataSame l r m) (b : DataSame l m n) : DataSame l r n :=
  ⟨a.state.trans b.state,a.scratch.trans b.scratch,a.actions.trans b.actions⟩

theorem stack_keeps (v : l.Valid i)
    (frame : Changes (scope l code).protected m n l.stack.Contains) : DataSame l m n :=
  ⟨frame.agree v.state.1 (writes_state l code) (fun a h st => v.stackState a ⟨st,h⟩),
   frame.agree v.scratch.1 (fun _ h => .inr (.inr (.inr (.inl h))))
     (fun a h st => v.stackScratch a ⟨st,h⟩),
   frame.agree v.actions.1 (fun _ h => .inr (.inr (.inr (.inr h))))
     (fun a h st => v.stackActions a ⟨st,h⟩)⟩

theorem DataSame.borrowed (v : l.Valid i) (same : DataSame l m n) : Borrowed l m n :=
  ⟨same.scratch.slice (off := 0) (len := 208) (by have := v.room; omega),
    same.state.inside (request_regions v).1,same.actions⟩

theorem DataSame.queue (v : l.Valid i) (same : DataSame l m n) (q : Queue m l i) : Queue n l i := by
  have ep := (same.borrowed v).endpoint
  have room := v.room
  have enough : 24 ≤ l.actions.bytes := by rw [v.queue]; have := v.capacity; omega
  have size : l.endpoint.bytes = 32 := by unfold Layout.endpoint; cases l.origin <;> rfl
  exact ⟨(same.scratch.word 16 (by omega)).trans q.ptr,
    (same.actions.first (by omega)).trans q.capacity,(same.actions.word 16 enough).trans q.used,
    fun k => (ep.octet k.val (by rw [size]; exact k.isLt)).trans (q.endpoint k)⟩

theorem ScratchOnly.extend (a : DataSame l r m) (write : ScratchOnly l m n off size)
    (b : DataSame l n t) : ScratchOnly l r t off size :=
  ⟨(write.scratch.before a.scratch).then_same b.scratch,
    a.state.trans (write.state.trans b.state),a.actions.trans (write.actions.trans b.actions)⟩

theorem Front.extend (v : l.Valid i) (f : Front l i r m) (same : DataSame l m n) :
    Front l i r n := by
  have room := v.room
  have data : SameBytes m n l.plaintext := same.scratch.slice (off := 5472) (len := 1304) (by omega)
  have keep : ScratchWrite l m n 6776 24 := ScratchWrite.same same.scratch
  exact ⟨f.header.keep v keep (by decide) (by decide) (by decide),
    f.borrowed.trans (same.borrowed v),f.plain.trans data,
    f.generated.follow v same.state,generator_preserved v f.next same.state⟩

theorem Dispatch.extend (v : l.Valid i) (after : Dispatch l i r m x) (same : DataSame l m n) :
    Dispatch l i r n x := by
  have room := v.room
  have nonce : SameBytes m n l.nonce := same.scratch.slice (off := 1216) (len := 12) (by omega)
  have out : SameBytes m n l.output := same.scratch.slice (off := 6776) (len := 1304) (by omega)
  refine ⟨nonce.initial_bytes (by change (reference i).nonce.toList.length ≤ 12; simp) after.nonce,
    after.state.trans same.state,same.queue v after.queue,after.old.trans same.actions,after.branch,?_,?_⟩
  · intro ok
    have packet := after.ready ok
    refine ⟨packet.fits,packet.length,packet.limit,out.list ?_ (Nat.le_refl _) packet.output,packet.send⟩
    have limit := packet.limit
    simp [Crypto.Reference.ByteList.WellFormed]
    omega
  · intro error
    have no := (after.failed error).1
    exact ⟨no,by unfold QueueResult; rw [no]; exact after.old.trans same.actions⟩

theorem DrawEffect.prepend (v : l.Valid i)
    (push : Changes (scope l code).protected r m l.frame.stack.Contains)
    (run : DrawEffect l i code m n d x) :
    DrawEffect l i code r n d x := by
  have stable := stack_keeps v (push.widen (Layout.frame_stack v).2)
  exact ⟨run.bytes,Generated.of_same stable.state run.generated,run.next,
    (push.widen (two := drawWrites l d) (fun _ h => .inl h)).trans run.frame⟩

end Discv5.SendMessage
