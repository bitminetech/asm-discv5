import ImportedProofs.Discv5SendMessage.Bounds

namespace Discv5.SendMessage.Layout
open Crypto.Baseline (Address Region)
open PacketEncode.Layout (WellLocated)

variable {l : Layout} {i : Input}

structure ReadLoan (l : Layout) (r : Region) : Prop where
  well : WellLocated r
  contained : Within r l.stateArea ∨ Within r l.scratch
  header : l.header.Disjoint r
  output : l.output.Disjoint r

variable (v : l.Valid i)
include v

theorem header_region : WellLocated l.header ∧ Within l.header l.scratch := by
  have room := v.room
  exact ⟨offset_aligned v.scratch (by omega) (by decide) (by decide),
    offset_within v.scratch.1 (by omega) (by decide)⟩

theorem output_region : WellLocated l.output ∧ Within l.output l.scratch ∧
    l.header.Disjoint l.output := by
  have room := v.room
  exact ⟨offset_aligned v.scratch (by omega) (by decide) (by decide),
    offset_within v.scratch.1 (by omega) (by decide),
    offsets_apart v.scratch.1 (by decide) (by omega) (by decide) (by decide)⟩

theorem state_read {off size : Nat} (room : off + size ≤ 245392) (pos : 0 < size)
    (aligned : off % 8 = 0) : ReadLoan l (atOffset l.stateArea off size) := by
  have w := offset_within v.state.1 room pos
  have internal := w.right (disjoint_flip v.stateScratch)
  exact ⟨offset_aligned v.state room pos aligned,.inl w,
    (header_region v).2.left internal,(output_region v).2.1.left internal⟩

theorem scratch_read {off size : Nat} (room : off + size ≤ 65536) (pos : 0 < size)
    (aligned : off % 8 = 0) (h : off + size ≤ 1200 ∨ 2264 ≤ off)
    (o : off + size ≤ 6776 ∨ 8080 ≤ off) :
    ReadLoan l (atOffset l.scratch off size) := by
  have space := v.room
  refine ⟨offset_aligned v.scratch (room.trans space) pos aligned,
    .inr (offset_within v.scratch.1 (room.trans space) pos),?_,?_⟩
  · rcases h with h|h
    · exact disjoint_flip (offsets_apart v.scratch.1 h (by omega) pos (by decide))
    · exact offsets_apart v.scratch.1 h (room.trans space) (by decide) pos
  · rcases o with o|o
    · exact disjoint_flip (offsets_apart v.scratch.1 o (by omega) pos (by decide))
    · exact offsets_apart v.scratch.1 o (room.trans space) (by decide) pos

theorem target_read : ReadLoan l l.target := by
  unfold target
  cases l.origin with
  | reply => exact scratch_read v (by decide) (by decide) (by decide) (by decide) (by decide)
  | request j => exact state_read v (by omega) (by decide) (by omega)

theorem endpoint_read : ReadLoan l l.endpoint := by
  unfold endpoint
  cases l.origin with
  | reply => exact scratch_read v (by decide) (by decide) (by decide) (by decide) (by decide)
  | request j => exact state_read v (by omega) (by decide) (by omega)

theorem key_read (count : Word) : ReadLoan l (l.encoder (selected i) count).secret := by
  cases found : selected i with
  | none =>
    change ReadLoan l l.probeKey
    exact scratch_read v (by decide) (by decide) (by decide) (by decide) (by decide)
  | some j =>
    have fit := selected_bound found
    change ReadLoan l (l.writeKey j)
    exact state_read v (by omega) (by decide) (by omega)

theorem message_read (hit : Option Nat) (count : Word) :
    ReadLoan l (l.encoder hit count).message := by
  cases hit
  · change ReadLoan l l.probeData
    exact scratch_read v (by decide) (by decide) (by decide) (by decide) (by decide)
  · change ReadLoan l l.plaintext
    exact scratch_read v (by decide) (by decide) (by decide) (by decide) (by decide)

end Discv5.SendMessage.Layout
