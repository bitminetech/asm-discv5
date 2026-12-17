import ImportedProofs.Discv5RequestDispatch.Transfer

namespace Discv5.RequestDispatch
open SendMessage
open Arm64 (Memory)
open Crypto.Baseline (Region Address)
open PacketEncode (SameBytes Bytes)
open Layout (atOffset)
open NodesPack (after SlotValue)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

open Reply (footprint loan Data)

def Edit (l : Layout) (code : Address → Prop) (r : Region) (m n : Memory) :=
  ∀ q, footprint l code q → ¬ l.stack.Contains q → ¬ r.Contains q → n.read8 q = m.read8 q

variable {l : Layout} {i : Input} {code : Address → Prop} {m n t : Memory} {j k : Fin 32}
variable {r u : Region} {dst src : Word} {count : Nat}

theorem Copied.edit (h : Copied l code dst src count n t) (push : Reply.CallFrame l code m n) :
    Edit l code ⟨dst,count⟩ m t :=
  fun q hit stack miss => (h.stable q hit miss).trans (push q hit stack)

theorem Edit.enlarge (h : Edit l code r m n) (sub : Within r u) : Edit l code u m n :=
  fun q hit stack miss => h q hit stack (fun bad => miss (sub.2 q bad))

theorem Edit.trans (h : Edit l code r m n) (f : Edit l code r n t) : Edit l code r m t :=
  fun q hit stack miss => (f q hit stack miss).trans (h q hit stack miss)

theorem Edit.text (h : Edit l code r m n) (g : Space l i code) (sub : Within r l.stateArea) :
    ∀ q, loan l code q → n.read8 q = m.read8 q := by
  intro q hit
  have apart := g.separate q hit
  exact h q (hit.elim Or.inl fun b => .inr (.inl b)) (fun a => apart (.inl a))
    (fun a => apart (.inr (.inl (sub.2 q a))))

theorem Edit.protected (h : Edit l code r m n) (g : Space l i code)
    (sub : Within r (requestTable l)) : Protected l m n := by
  have st := sub.trans (table_inside g.valid)
  have same (q) (a : Data l q) (miss : ¬ r.Contains q) :=
    h q (g.data a).1 (g.data a).2.2 miss
  have pre : Within (workPrefix l) l.scratch := g.scratch_inside (by decide) (by decide)
  refine ⟨⟨pre.1,?_⟩,⟨g.valid.actions.1,?_⟩,?_⟩
  · intro q b
    exact same q (.inr (.inl (pre.2 q b))) (fun e => g.valid.stateScratch q ⟨st.2 q e,pre.2 q b⟩)
  · intro q b
    exact same q (.inr (.inr b)) (fun e => g.valid.stateActions q ⟨st.2 q e,b⟩)
  · intro q b miss _
    exact same q (.inl b) (fun e => miss (sub.2 q e))

theorem Edit.field (h : Edit l code r m n) (g : Space l i code) (sub : Within u l.stateArea)
    (gap : u.Disjoint r) : SameBytes m n u := by
  refine ⟨sub.1,?_⟩
  intro q hit
  have d := g.data (.inl (sub.2 q hit))
  exact h q d.1 d.2.2 (fun a => gap q ⟨hit,a⟩)

theorem Edit.other (h : Edit l code (record l j.val) m n) (g : Space l i code)
    (ne : k ≠ j) : SameBytes m n (record l k.val) := by
  apply h.field g (record_inside g.valid k.isLt)
  rcases Nat.lt_or_gt_of_ne (fun eq => ne (Fin.ext eq)) with lt|gt
  · exact record_disjoint g.valid k.isLt j.isLt lt
  · exact fun q hit => record_disjoint g.valid j.isLt k.isLt gt q ⟨hit.2,hit.1⟩

def challenge (l : Layout) (j : Fin 32) := atOffset (record l j.val) 112 12

theorem challenge_within (v : l.Valid i) (j : Fin 32) :
    Within (challenge l j) (record l j.val) :=
  offset_within (record_inside v j.isLt).1 (by change 112+12 ≤ 152; decide) (by decide)

theorem nonce_transfer (g : Space l i code) (j : Fin 32) :
    Transfer l ((record l j.val).base+112) l.nonce.base 12 := by
  have out := (challenge_within g.valid j).trans (record_inside g.valid j.isLt)
  have src : Within l.nonce l.scratch := g.scratch_inside (by decide) (by decide)
  exact ⟨out,src.1,fun q hit => g.valid.stateScratch q ⟨out.2 q hit.2,src.2 q hit.1⟩⟩

theorem challenge_written (g : Space l i code) (post : Functional l i m n)
    (frame : Reply.CallFrame l code n t) {u : Memory}
    (out : Copied l code ((record l j.val).base+112) l.nonce.base 12 t u) :
    Bytes u ((record l j.val).base+112) (reference i).nonce.toList ∧
    Edit l code (challenge l j) n u := by
  refine ⟨?_,out.edit frame⟩
  intro k hk
  have fit : k < 12 := by simpa using hk
  have src : Within l.nonce l.scratch := g.scratch_inside (by decide) (by decide)
  have a := g.data (.inr (.inl (src.2 _ (show l.nonce.Contains (l.nonce.base+BitVec.ofNat 64 k) from by
    have bound : l.nonce.base.toNat + 12 ≤ 2^64 := src.1
    simp only [Region.Contains,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show k < 2^64 by omega),
      Nat.mod_eq_of_lt (show l.nonce.base.toNat+k < 2^64 by omega)]
    change _ ∧ _ < l.nonce.base.toNat + 12
    omega))))
  exact (out.byte k fit).trans ((frame _ a.1 a.2.2).trans (post.nonce k hk))

end Discv5.RequestDispatch
