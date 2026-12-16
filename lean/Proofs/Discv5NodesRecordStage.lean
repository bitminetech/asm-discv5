import Proofs.Discv5NodesRecordSelfLoan

namespace Discv5.NodesRecord
open Discv5.Baseline
open Discv5.OnAddNode (Inside window window_inside window_base)

/-- Only these two fields are copied. Bytes 65 through 71 of the temporary
view are padding and the endpoint starts at byte 72. -/
inductive Field where
  | identifier
  | key

namespace Field

def width : Field → Nat | .identifier => 32 | .key => 33
def offset : Field → Nat | .identifier => 0 | .key => 32
def source (f : Field) (l : Layout) : Region := window l.output.base f.offset f.width
def dest (f : Field) (l : Layout) : Region := window l.view.base f.offset f.width

variable (f : Field) {l : Layout}

theorem length_word : (BitVec.ofNat 64 f.width).toNat = f.width := by cases f <;> rfl

theorem source_fit : f.offset + f.width ≤ 3208 := by cases f <;> decide
theorem dest_fit : f.offset + f.width ≤ 65 := by cases f <;> decide

theorem source_inside (v : l.Valid) : Inside (f.source l) l.output :=
  window_inside (Layout.output_inside v).1 (by change f.offset < 3208; cases f <;> decide) f.source_fit

theorem dest_inside (v : l.Valid) : Inside (f.dest l) l.view :=
  window_inside (Layout.view_inside v).1 (by change f.offset < 104; cases f <;> decide)
    (by change f.offset + f.width ≤ 104; have := f.dest_fit; omega)

theorem dest_workspace (v : l.Valid) : Inside (f.dest l) l.workspace :=
  (f.dest_inside v).trans (Layout.view_inside v)

theorem separate (v : l.Valid) : (f.source l).Disjoint (f.dest l) :=
  (f.source_inside v).apart (f.dest_inside v) (Layout.output_view v)

theorem dest_byte (v : l.Valid) {i : Nat} (hi : i < f.width) :
    (f.dest l).Contains ((f.dest l).base + BitVec.ofNat 64 i) := by
  have fit : i < (f.dest l).size := hi
  rw [Region.Contains,window_base (f.dest_inside v).1 fit]
  omega

theorem view_byte (v : l.Valid) {i : Nat} (hi : i < f.width) :
    l.view.Contains ((f.dest l).base + BitVec.ofNat 64 i) :=
  (f.dest_inside v).2 _ (f.dest_byte v hi)

theorem dest_base (v : l.Valid) : (f.dest l).base.toNat = l.view.base.toNat + f.offset :=
  window_base (Layout.view_inside v).1 (by change f.offset < 104; cases f <;> decide)

theorem endpoint_safe (v : l.Valid) : (f.dest l).Disjoint l.endpointBuffer := by
  apply OnAddNode.ends_before
  have e : l.endpointBuffer.base.toNat = l.view.base.toNat + 72 :=
    window_base (Layout.view_inside v).1 (by change 72 < 104; decide)
  have := f.dest_fit
  rw [f.dest_base v,e]
  change l.view.base.toNat + f.offset + f.width ≤ _
  omega

theorem key_safe (v : l.Valid) : (identifier.dest l).Disjoint (key.dest l) := by
  apply OnAddNode.ends_before
  rw [identifier.dest_base v,key.dest_base v]
  change l.view.base.toNat + 0 + 32 ≤ l.view.base.toNat + 32
  omega

theorem id_source (l : Layout) : (identifier.source l).base = l.output.base := BitVec.add_zero _
theorem id_dest (l : Layout) : (identifier.dest l).base = l.view.base := BitVec.add_zero _
theorem key_source (l : Layout) : (key.source l).base = l.workspace.base+2296#64 := by
  change (l.workspace.base+2264#64)+32#64 = _
  rw [BitVec.add_assoc]
  rfl
theorem key_dest (l : Layout) : (key.dest l).base = l.view.base+32#64 := rfl

end Field

def FieldWritten (l : Layout) (f : Field) (before after : OnAddNode.Bytes) : Prop :=
  OnAddNode.observeBytes after (f.dest l).base f.width =
    OnAddNode.observeBytes before (f.source l).base f.width

end Discv5.NodesRecord
