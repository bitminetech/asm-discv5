import ImportedProofs.Discv5RequestDispatch.Separate
import ImportedProofs.Discv5Reply.Frame

namespace Discv5.RequestDispatch
open SendMessage
open Arm64 (Memory)
open Crypto.Baseline (Region Address)
open PacketEncode (SameBytes Bytes)
open Layout (atOffset)
open NodesPack (after SlotValue)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

open Reply (upper footprint loan Data)

def Writes (l : Layout) (q : Address) :=
  l.stack.Contains q ∨ (window l 11016 37).Contains q ∨ l.plaintext.Contains q

def Unchanged (l : Layout) (code : Address → Prop) (m n : Memory) :=
  ∀ q, footprint l code q → ¬Writes l q → n.read8 q = m.read8 q

variable {l : Layout} {i : Input} {code : Address → Prop} {m n : Memory} {d : Nat} {q : Address}

theorem Space.data (g : Space l i code) (d : Data l q) :
    footprint l code q ∧ ¬ (upper l).Contains q ∧ ¬ l.stack.Contains q := by
  refine ⟨.inr (.inr (.inr d)),fun h => ?_,fun h => ?_⟩
  · have t := g.frame q h
    exact d.elim t.1 (fun e => e.elim t.2.1 t.2.2)
  · exact d.elim (fun e => g.valid.stackState q ⟨h,e⟩) (fun e => e.elim
      (fun a => g.valid.stackScratch q ⟨h,a⟩) (fun a => g.valid.stackActions q ⟨h,a⟩))

theorem Space.writes (g : Space l i code) (room : d+d ≤ l.depth) :
    ∀ r ∈ outputs l d, r.Contains q → Writes l q := by
  intro r mem h
  simp only [outputs,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact .inl ((g.stackAt_in (off := d) (n := d) (by omega) (by omega)).2 q h)
  · exact .inl ((g.stackAt_in (off := d+d) (n := d) room (by omega)).2 q h)
  · exact .inr (.inl h)
  · exact .inr (.inr h)

theorem Space.inside (g : Space l i code) (h : Writes l q) : privateArea l q := by
  rcases h with st|tmp|out
  · exact .inl st
  · exact .inr (.inr (.inl ((g.scratch_inside (off := 11016) (n := 37) (by decide) (by decide)).2 q tmp)))
  · exact .inr (.inr (.inl ((g.scratch_inside (off := 5472) (n := 1304) (by decide) (by decide)).2 q out)))

theorem Unchanged.loan (same : Unchanged l code m n) (g : Space l i code)
    (hit : Reply.loan l code q) : n.read8 q = m.read8 q :=
  same q (hit.elim Or.inl fun e => .inr (.inl e)) fun h => g.separate q hit (g.inside h)

theorem Unchanged.stable (same : Unchanged l code m n) (g : Space l i code) : Reply.Stable l m n := by
  have room := g.valid.room
  have tmp := g.scratch_inside (off := 11016) (n := 37) (by decide) (by decide)
  have out := g.scratch_inside (off := 5472) (n := 1304) (by decide) (by decide)
  have pre : Within (workPrefix l) l.scratch := offset_within g.valid.scratch.1 (by omega) (by decide)
  have left : (workPrefix l).Disjoint (window l 11016 37) :=
    offsets_apart g.valid.scratch.1 (by decide) (by omega) (by decide) (by decide)
  have right : (workPrefix l).Disjoint l.plaintext :=
    offsets_apart g.valid.scratch.1 (by decide) (by omega) (by decide) (by decide)
  refine ⟨⟨g.valid.state.1,?_⟩,⟨pre.1,?_⟩,⟨g.valid.actions.1,?_⟩⟩
  · intro x h
    have a := g.data (.inl h)
    apply same x a.1
    rintro (s|t|u)
    · exact a.2.2 s
    · exact g.valid.stateScratch x ⟨h,tmp.2 x t⟩
    · exact g.valid.stateScratch x ⟨h,out.2 x u⟩
  · intro x h
    have a := g.data (.inr (.inl (pre.2 x h)))
    apply same x a.1
    rintro (s|t|u)
    · exact a.2.2 s
    · exact left x ⟨h,t⟩
    · exact right x ⟨h,u⟩
  · intro x h
    have a := g.data (.inr (.inr h))
    apply same x a.1
    rintro (s|t|u)
    · exact a.2.2 s
    · exact g.valid.scratchActions x ⟨tmp.2 x t,h⟩
    · exact g.valid.scratchActions x ⟨out.2 x u,h⟩

end Discv5.RequestDispatch
