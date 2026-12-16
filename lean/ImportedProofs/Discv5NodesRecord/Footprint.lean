import ImportedProofs.Discv5OnAddNode.Footprint
import Proofs.Discv5NodesRecordCounter
import Proofs.Discv5NodesRecordStack

namespace Discv5.NodesRecord
open Discv5.Baseline
open Discv5.OnAddNode (SpanIn Inside)

def WrapperWrite (l : Layout) (x : Address × Nat) : Prop :=
  SpanIn l.stack x ∨ SpanIn l.workspace x ∨
  ∃ i, l.lookupIndex = some i ∧ SpanIn l.found x

def WrapperRead (l : Layout) (x : Address × Nat) : Prop :=
  WrapperWrite l x ∨ SpanIn l.request x ∨ (l.target = .x86_64 ∧ SpanIn ⟨l.sp,8⟩ x)

variable {l : Layout}

theorem item_read (v : l.Valid) (off : Nat) (fit : off + 8 ≤ 32) :
    WrapperRead l (l.item.base+BitVec.ofNat 64 off,8) :=
  .inl (.inr (.inl (((SpanIn.offset (Layout.item_inside v).1 fit).includeIn
    (Layout.item_inside v)).includeIn (Layout.items_inside v))))

theorem tag_read (v : l.Valid) : WrapperRead l (l.item.base,8) := by
  simpa using item_read v 0 (by decide)

theorem stage_write (v : l.Valid) (off : Nat) (fit : off+8 ≤ 328) :
    WrapperWrite l (l.record.base+BitVec.ofNat 64 off,8) :=
  .inr (.inl ((SpanIn.offset (Layout.record_inside v).1 fit).includeIn (Layout.record_inside v)))

theorem decoder_write (v : l.Valid) : WrapperWrite l (l.decoder.base,8) :=
  .inr (.inl ((SpanIn.start (Layout.decoder_inside v).1
    (by change 8 ≤ 10240; decide)).includeIn (Layout.decoder_inside v)))

theorem work_read (v : l.Valid) (off : Nat) (fit : off+8 ≤ 65536) :
    WrapperRead l (l.workspace.base+BitVec.ofNat 64 off,8) :=
  .inl (.inr (.inl (SpanIn.offset v.workspaceValid (Nat.le_trans fit v.workspaceRoom))))

theorem request_count_read (v : l.Valid) : WrapperRead l (l.request.base+136#64,1) :=
  .inr (.inl (SpanIn.offset (i := 136) (Layout.request_bounds v).1.1 (by change 136+1 ≤ 152; decide)))

theorem request_half_read {a : Address} (inRequest : Inside (⟨a,2⟩ : Region) l.request) :
    WrapperRead l (a,2) :=
  .inr (.inl ((SpanIn.start inRequest.1 (Nat.le_refl 2)).includeIn inRequest))

theorem counter_write (v : l.Valid) {idx : Nat} (slot : l.lookupIndex = some idx) :
    WrapperWrite l (l.found.base,8) :=
  .inr (.inr ⟨idx,slot,fun _ hit => Layout.found_byte v slot hit⟩)

theorem link_write (v : l.Valid) (target : l.target = .x86_64) :
    WrapperWrite l (l.childSP,8) := by
  have sub := (Layout.stack_partition v).2.1
  exact .inl ((SpanIn.start sub.1 (by change 8 ≤ l.target.linkBytes; rw [target]; decide)).includeIn sub)

end Discv5.NodesRecord
