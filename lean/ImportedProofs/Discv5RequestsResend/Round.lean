import ImportedProofs.Discv5RequestsResend.Order

namespace Discv5.RequestsResend
open RequestDispatch
open SendMessage (Layout Word Input)
open Arm64 (Memory)
open PacketEncode (SameBytes Bytes)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

/-- The history carries the actual pre- and post-call memories through each
    resend. The comparison calls may only change temporary stack bytes. -/
inductive History (l : Layout) (code : Word → Prop) (initial : Memory) :
    List Emission → Memory → Prop where
  | start {t} (save : Reply.SaveFrame l code initial t) : History l code initial [] t
  | frame {xs s t} (prior : History l code initial xs s) (push : Reply.CallFrame l code s t) :
      History l code initial xs t
  | add {xs s t j i} (prior : History l code initial xs s)
      (change : Updated l code j i s t) :
      History l code initial (xs ++ [⟨j.val,i,SendMessage.reference i⟩]) t

structure Written (l : Layout) (j : Fin 32) (i : Input) (m n : Memory) : Prop where
  nonce : ∀ k < 12, n.read8 (cell l j (112+k)) = nonceAt i k
  expiry : n.read64 (cell l j 128) = i.now+1000
  fixed : ∀ k, k < 152 → (k < 112 ∨ 124 ≤ k ∧ k < 128 ∨ 136 ≤ k) →
    n.read8 (cell l j k) = m.read8 (cell l j k)

def ResultAt (l : Layout) (k : Fin 32) (m n : Memory) (i : Input) (j : Fin 32) :=
  if active l m k j.val then Written l j (issue l m k i j).input m n
  else SameBytes m n (record l j.val)

structure Round (l : Layout) (code : Word → Prop) (k : Fin 32)
    (m n : Memory) (i : Input) (pos : Nat) : Prop where
  scan : Scan l code k m n (feed l m k i pos) pos
  history : History l code m (orders l m k i pos) n
  earlier : ∀ j : Fin 32, j.val < pos → ResultAt l k m n i j

variable {l : Layout} {i : Input} {code : Word → Prop} {m n t : Memory} {j k : Fin 32} {pos : Nat}

theorem ResultAt.stable (h : ResultAt l k m n i j) (same : SameBytes n t (record l j.val)) :
    ResultAt l k m t i j := by
  unfold ResultAt at *
  split at h <;> rename_i eq
  · rw [if_pos eq]
    exact ⟨fun z hz => (same.octet (112+z) (by change 112+z < 152; omega)).trans (h.nonce z hz),
      (same.word 128 (by change 128+8 ≤ 152; decide)).trans h.expiry,
      fun z hz other => (same.octet z hz).trans (h.fixed z hz other)⟩
  · rw [if_neg eq]
    exact h.trans same

theorem begin_round (g : Space l i code) (data : Core m l i)
    (peer : Node m (record l k.val).base i) (save : Reply.SaveFrame l code m n) :
    Round l code k m n i 0 :=
  ⟨begin_scan g data peer save,.start save,fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩

theorem Round.push (h : Round l code k m n i pos) (frame : Reply.CallFrame l code n t) :
    Round l code k m t i pos := by
  have stable := call_stable h.scan.space frame
  exact ⟨h.scan.push frame,.frame h.history frame,fun r hr =>
    (h.earlier r hr).stable (stable.state.inside (record_inside h.scan.space.valid r.isLt))⟩

theorem Round.skip (h : Round l code k m n i j.val) (no : active l m k j.val = false) :
    Round l code k m n i (j.val+1) := by
  refine ⟨?_,?_,?_⟩
  · rw [feed,skip_indices no]; exact h.scan.advance
  · rw [orders,skip_indices no]; exact h.history
  · intro r hr
    by_cases eq : r = j
    · subst r
      simp only [ResultAt,no,Bool.false_eq_true,if_false]
      exact h.scan.future j (Nat.le_refl _)
    exact h.earlier r (by omega)

theorem Round.emit (h : Round l code k m n i j.val) (yes : active l m k j.val = true)
    (out : Updated l code j (issue l m k i j).input n t) :
    Round l code k m t i (j.val+1) := by
  refine ⟨?_,?_,?_⟩
  · rw [feed_next yes]; exact h.scan.sent yes out
  · rw [ordered_next yes]; exact .add h.history out
  · intro r hr
    by_cases eq : r = j
    · subst r
      rw [ResultAt,if_pos yes]
      have old := h.scan.future j (Nat.le_refl _)
      refine ⟨?_,out.deadline,fun z hz away => (out.same z hz away).trans (old.octet z hz)⟩
      intro z hz
      rw [cell,BitVec.ofNat_add,← BitVec.add_assoc]
      exact out.challenge z hz
    exact (h.earlier r (by omega)).stable (out.other r eq)

theorem Round.result (h : Round l code k m n i 32) :
    History l code m (reference m l i (record l k.val).base) n ∧
    (∀ r : Fin 32, ResultAt l k m n i r) ∧ SameBytes m n (record l k.val) ∧
    SameBytes m n (requestCounter l) ∧ Core n l (feed l m k i 32) :=
  ⟨h.history,fun r => h.earlier r r.isLt,h.scan.first,h.scan.counter,h.scan.data⟩

end Discv5.RequestsResend
