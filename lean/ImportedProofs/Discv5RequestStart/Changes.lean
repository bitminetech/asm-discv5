import ImportedProofs.Discv5RequestDispatch.Patch
import ImportedProofs.Discv5RequestStart.Prepare

namespace Discv5.RequestStart
open RequestDispatch
open SendMessage (Layout Word Input)
open Arm64 (Memory)
open PacketEncode (SameBytes Bytes)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

open Crypto.Baseline (Region Address)
open SendMessage (Within workPrefix offsets_apart)
open Reply (footprint Data)

def Changes (l : Layout) (code : Address → Prop) (j : Fin 32) (m n : Memory) :=
  ∀ q, footprint l code q → ¬ l.stack.Contains q → ¬ (requestCounter l).Contains q →
    ¬ (record l j.val).Contains q → n.read8 q = m.read8 q

variable {l : Layout} {i : Input} {code : Address → Prop} {m n t : Memory} {j k : Fin 32}

theorem Changes.prepend (h : Changes l code j n t) (e : Edit l code (record l j.val) m n) :
    Changes l code j m t :=
  fun q area sp cnt miss => (h q area sp cnt miss).trans (e q area sp miss)

theorem Changes.extend (h : Changes l code j m n) (e : Edit l code (record l j.val) n t) :
    Changes l code j m t :=
  fun q area sp cnt miss => (e q area sp miss).trans (h q area sp cnt miss)

theorem Changes.text (h : Changes l code j m n) (g : Space l i code) :
    ∀ q, Reply.loan l code q → n.read8 q = m.read8 q := by
  intro q a
  have sep := g.separate q a
  exact h q (a.elim Or.inl fun b => .inr (.inl b)) (fun w => sep (.inl w))
    (fun w => sep (.inr (.inl ((counter_inside g.valid).2 q w))))
    (fun w => sep (.inr (.inl ((record_inside g.valid j.isLt).2 q w))))

theorem Changes.protected (h : Changes l code j m n) (g : Space l i code) :
    Protected l m n := by
  have same (q) (a : Data l q) (sep : ¬ (requestCounter l).Contains q)
      (miss : ¬ (record l j.val).Contains q) := h q (g.data a).1 (g.data a).2.2 sep miss
  have pre : Within (workPrefix l) l.scratch := g.scratch_inside (by decide) (by decide)
  have slot := record_inside g.valid j.isLt
  have id := counter_inside g.valid
  refine ⟨⟨pre.1,?_⟩,⟨g.valid.actions.1,?_⟩,?_⟩
  · intro q b
    have work := pre.2 q b
    exact same q (.inr (.inl work)) (fun e => g.valid.stateScratch q ⟨id.2 q e,work⟩)
      (fun e => g.valid.stateScratch q ⟨slot.2 q e,work⟩)
  · intro q b
    exact same q (.inr (.inr b)) (fun e => g.valid.stateActions q ⟨id.2 q e,b⟩)
      (fun e => g.valid.stateActions q ⟨slot.2 q e,b⟩)
  · intro q b miss sep
    exact same q (.inl b) sep (fun e => miss ((inside_table g.valid j.isLt).2 q e))

theorem counter_gap (g : Space l i code) (j : Fin 32) :
    (record l j.val).Disjoint (requestCounter l) := by
  have size : l.stateArea.bytes = 245392 := rfl
  have fit := j.isLt
  have gap : (requestCounter l).Disjoint (record l j.val) :=
    offsets_apart g.valid.state.1 (by omega) (by omega) (by decide) (by decide)
  exact fun q h => gap q ⟨h.2,h.1⟩

theorem Changes.other (h : Changes l code j m n) (g : Space l i code) (ne : k ≠ j) :
    SameBytes m n (record l k.val) := by
  have sub := record_inside g.valid k.isLt
  refine ⟨sub.1,?_⟩
  intro q hit
  have a := g.data (.inl (sub.2 q hit))
  apply h q a.1 a.2.2 (fun bad => counter_gap g k q ⟨hit,bad⟩)
  intro bad
  rcases Nat.lt_or_gt_of_ne (fun eq => ne (Fin.ext eq)) with lt|gt
  · exact record_disjoint g.valid k.isLt j.isLt lt q ⟨hit,bad⟩
  · exact record_disjoint g.valid j.isLt k.isLt gt q ⟨bad,hit⟩

def Tagged (l : Layout) (code : Address → Prop) (j : Fin 32) (id : Word) (m n : Memory) :=
  ∃ u, Store l code m u (l.state+176) 8 id ∧ Patch l code u n j 104 8 id

theorem Tagged.result {id : Word} (h : Tagged l code j id m n) (g : Space l i code) :
    Changes l code j m n ∧ n.read64 (l.state+176) = id ∧ n.read64 (cell l j 104) = id ∧
    ∀ k, k < 152 → k < 104 ∨ 112 ≤ k → n.read8 (cell l j k) = m.read8 (cell l j k) := by
  obtain ⟨u,root,slot⟩ := h
  have one : Edit l code (requestCounter l) m u := root.edit (counter_inside g.valid).1
  have two := slot.change g (by decide) (by decide)
  have keep := one.field g (record_inside g.valid j.isLt) (counter_gap g j)
  have change : Changes l code j m u := fun q area sp cnt _ => one q area sp cnt
  refine ⟨change.extend two,((two.counter g).first (Nat.le_refl 8)).trans root.word,Store.word slot,?_⟩
  intro k hk away
  exact (slot.keep g hk (by decide) away).trans (keep.octet k hk)

end Discv5.RequestStart
