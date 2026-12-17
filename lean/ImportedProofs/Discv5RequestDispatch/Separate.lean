import ImportedProofs.Discv5RequestDispatch.Space

namespace Discv5.RequestDispatch
open SendMessage
open Arm64 (Memory)
open Crypto.Baseline (Region Address)
open PacketEncode (SameBytes Bytes)
open Layout (atOffset)
open NodesPack (after SlotValue)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {l : Layout} {i : Input} {code : Address → Prop} {j d : Nat}
namespace Space
variable (g : Space l i code)
include g

theorem work_stack {off n x y : Nat} (lo : off ≤ l.depth) (hi : n ≤ off+l.linkBytes)
    (fit : x+y ≤ 65536) (pos : 0 < y) :
    (native (stackAt l off n)).Disjoint (native (window l x y)) := by
  intro q a b
  exact g.valid.stackScratch q ⟨(g.stackAt_in lo hi).2 q a,(g.scratch_inside fit pos).2 q b⟩

theorem outputs_separate (room : d+d ≤ l.depth) : (outputs l d).Pairwise Baseline.Region.Disjoint := by
  have tmp : (window l 5472 1304).Disjoint (window l 11016 37) :=
    offsets_apart g.valid.scratch.1 (by decide) (by have := g.valid.room; omega) (by decide) (by decide)
  simp only [outputs,List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq,IsEmpty.forall_iff,implies_true,List.Pairwise.nil,and_true]
  exact ⟨⟨g.stack_gap room,g.work_stack (by omega) (by omega) (by decide) (by decide),
    g.work_stack (by omega) (by omega) (by decide) (by decide)⟩,
    ⟨g.work_stack room (by omega) (by decide) (by decide),
      g.work_stack room (by omega) (by decide) (by decide)⟩,
    fun q a b => tmp q ⟨b,a⟩⟩

theorem return_gap (room : d+d ≤ l.depth) :
    ∀ r ∈ outputs l d, (native (stackAt l 0 l.linkBytes)).Disjoint r := by
  intro r mem
  simp only [outputs,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact g.stack_below room (.inl rfl)
  · exact g.stack_below room (.inr rfl)
  · exact g.work_stack (by omega) (by omega) (by decide) (by decide)
  · exact g.work_stack (by omega) (by omega) (by decide) (by decide)

theorem state_gap (room : d+d ≤ l.depth) {r : Region} (inside : Within r l.stateArea) :
    ∀ w ∈ outputs l d, (native r).Disjoint w := by
  intro w mem q h t
  have a := inside.2 q h
  simp only [outputs,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact g.valid.stackState q ⟨(g.stackAt_in (off := d) (n := d) (by omega) (by omega)).2 q t,a⟩
  · exact g.valid.stackState q ⟨(g.stackAt_in (off := d+d) (n := d) room (by omega)).2 q t,a⟩
  · exact g.valid.stateScratch q ⟨a,(g.scratch_inside (off := 11016) (n := 37) (by decide) (by decide)).2 q t⟩
  · exact g.valid.stateScratch q ⟨a,(g.scratch_inside (off := 5472) (n := 1304) (by decide) (by decide)).2 q t⟩

theorem source_gap (room : d+d ≤ l.depth) (fit : j < 32) :
    ∀ r ∈ sources l j, ∀ w ∈ outputs l d, r.Disjoint w := by
  intro r mem
  simp only [sources,List.mem_cons,List.not_mem_nil,or_false] at mem
  have len : l.stateArea.bytes = 245392 := rfl
  rcases mem with rfl|rfl|rfl
  · exact g.state_gap room (offset_within g.valid.state.1 (by omega) (by decide))
  · intro w wh q a b
    simp only [outputs,List.mem_cons,List.not_mem_nil,or_false] at wh
    have size := g.valid.room
    rcases wh with rfl|rfl|rfl|rfl
    · exact g.work_stack (off := d) (n := d) (x := 8) (y := 8) (by omega) (by omega) (by decide) (by decide) q b a
    · exact g.work_stack (off := d+d) (n := d) (x := 8) (y := 8) room (by omega) (by decide) (by decide) q b a
    · have gap : (window l 8 8).Disjoint (window l 11016 37) :=
        offsets_apart g.valid.scratch.1 (by decide) (by omega) (by decide) (by decide)
      exact gap q ⟨a,b⟩
    · have gap : (window l 8 8).Disjoint (window l 5472 1304) :=
        offsets_apart g.valid.scratch.1 (by decide) (by omega) (by decide) (by decide)
      exact gap q ⟨a,b⟩
  · exact g.state_gap room (seq_inside g.valid)

theorem code_gap (room : d+d ≤ l.depth) {r : Baseline.Region}
    (text : ∀ q, r.Contains q → code q) : ∀ w ∈ outputs l d, r.Disjoint w :=
  fun w hw q h t => (g.text q (text q h)).2 (g.output_owned room w hw q t)

end Space
end Discv5.RequestDispatch
