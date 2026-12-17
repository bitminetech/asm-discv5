import ImportedProofs.Discv5SendMessage.DrawScope

namespace Discv5.SendMessage

open Crypto.Baseline (Address Region)
open Arm64 (Memory)
open Layout (atOffset)
open Crypto.ARM64.Imported (caller_region_contains_offset)

variable {l : Layout} {i : Input} {r m n t : Memory} {code : Address → Prop} {j : Nat}

theorem source_area (v : l.Valid i) : Within l.sourceId l.stateArea :=
  offset_within v.state.1 (by change 72 + 32 ≤ 245392; decide) (by decide)

theorem copied_area (v : l.Valid i) : Within l.outgoingId l.scratch :=
  offset_within v.scratch.1 (by have := v.room; omega) (by decide)

def noncePrefix (l : Layout) := atOffset l.scratch 1216 4

theorem count_area (v : l.Valid i) : Within (noncePrefix l) l.scratch :=
  offset_within v.scratch.1 (by have := v.room; omega) (by decide)

theorem source_separate (v : l.Valid i) : l.sourceId.Disjoint l.outgoingId :=
  (copied_area v).right ((source_area v).left v.stateScratch)

theorem copy_read (v : l.Valid i) (input : Inputs r l i)
    (start : Opening l i code r m n) (iv : DrawEffect l i code n t .iv i.start)
    {u : Memory} (stable : DataSame l t u) :
    PacketEncode.Bytes u l.sourceId.base i.localId.toList := by
  have src := stable.state.inside (d := l.sourceId) (source_area v)
  exact src.initial_bytes (by change i.localId.toList.length ≤ 32; simp) (start.source v input iv)

theorem copy_front (v : l.Valid i) (sep : CodeSeparate l code) {u b : Memory}
    (start : Opening l i code r m n) (iv : DrawEffect l i code n t .iv i.start)
    (push : Changes (scope l code).protected t u l.frame.stack.Contains)
    (copy : Changes (scope l code).protected u b l.outgoingId.Contains)
    (data : PacketEncode.Bytes b l.outgoingId.base i.localId.toList) :
    Front l i r b ∧ Preserved l code m b := by
  have effect := field_write (off := 1240) (size := 32) v sep (by decide) (by decide) (by decide)
    ((push.widen (fun _ h => Or.inl h)).trans (copy.widen (fun _ h => Or.inr h)))
  exact ⟨front_ready v start.write start.zero iv effect.1 data,
    (start.kept.trans (iv.preserves v sep)).trans effect.2⟩

theorem count_written (v : l.Valid i) (sep : CodeSeparate l code)
    (push : Changes (scope l code).protected m n l.frame.stack.Contains)
    (store : Changes (scope l code).protected n t (noncePrefix l).Contains) :
    ScratchOnly l m t 1216 4 ∧ Preserved l code m t :=
  field_write v sep (by decide) (by decide) (by decide)
    ((push.widen (fun _ h => Or.inl h)).trans (store.widen (fun _ h => Or.inr h)))

theorem field_outside (sep : CodeSeparate l code)
    {dst : Region} (within : Within dst l.scratch)
    {base : Address} {size : Nat} (image : ∀ k < size, code (base+BitVec.ofNat 64 k))
    {x k : Nat} (hx : x < dst.bytes) (hk : k < size) :
    base + BitVec.ofNat 64 k ≠ dst.base + BitVec.ofNat 64 x := by
  intro eq
  have h := (sep.text _ (image k hk)).2
  rw [eq] at h
  exact h (within.2 _ (caller_region_contains_offset _ within.1 x hx))

end Discv5.SendMessage
