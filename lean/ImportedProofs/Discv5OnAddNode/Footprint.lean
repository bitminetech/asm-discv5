import Proofs.Discv5OnAddNodeCapacity

namespace Discv5.OnAddNode
open Discv5.Baseline

def SpanIn (r : Region) (x : Address × Nat) : Prop :=
  ∀ i < x.2, r.Contains (x.1 + BitVec.ofNat 64 i)

def CanRead (l : Layout) (x : Address × Nat) : Prop :=
  SpanIn l.stack x ∨ SpanIn l.event x ∨ (l.target = .x86_64 ∧ SpanIn ⟨l.sp,8⟩ x)

def CanWrite (l : Layout) (x : Address × Nat) : Prop :=
  SpanIn l.stack x ∨ SpanIn l.workspace x

theorem SpanIn.includeIn {r q : Region} {x} (h : SpanIn r x) (sub : Inside r q) :
    SpanIn q x := fun i hi => sub.2 _ (h i hi)

theorem SpanIn.offset {r : Region} {i n : Nat} (valid : r.Valid) (room : i+n ≤ r.size) :
    SpanIn r (r.base + BitVec.ofNat 64 i,n) := by
  intro j hj
  change j < n at hj
  have fit : i + j < r.size := by omega
  change r.Contains (r.base + BitVec.ofNat 64 i + BitVec.ofNat 64 j)
  rw [BitVec.add_assoc,← BitVec.ofNat_add,Region.Contains,window_base valid fit]
  omega

theorem SpanIn.start {r : Region} {n : Nat} (valid : r.Valid) (room : n ≤ r.size) :
    SpanIn r (r.base,n) := by
  simpa using offset (i := 0) valid (by simpa using room : 0+n ≤ r.size)

variable {l : Layout}

theorem event_read (v : l.Valid) : CanRead l (l.event.base+16#64,8) :=
  .inr (.inl (SpanIn.offset (i := 16) v.eventValid (Nat.le_trans (Nat.le_add_right 24 _) v.eventRoom)))

theorem record_write (v : l.Valid) (off : Nat) (fit : off+8 ≤ 24) :
    CanWrite l (l.record.base + BitVec.ofNat 64 off,8) := by
  have record := Layout.record_inside v
  exact .inr ((SpanIn.offset record.1 (Nat.le_trans fit (by decide : 24 ≤ 328))).includeIn record)

theorem capacity_write (v : l.Valid) : CanWrite l (l.decoder.base,8) :=
  .inr ((SpanIn.start (Layout.decoder_inside v).1 (by decide : 8 ≤ 10240)).includeIn (Layout.decoder_inside v))

end Discv5.OnAddNode
