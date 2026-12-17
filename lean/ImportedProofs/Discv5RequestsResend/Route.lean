import ImportedProofs.Discv5RequestsResend.Scan
import ImportedProofs.Discv5RequestDispatch.Chain

namespace Discv5.RequestsResend
open RequestDispatch
open SendMessage (Layout Word Input)
open Arm64 (Memory)
open PacketEncode (SameBytes Bytes)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

inductive Local where
  | enter
  | self
  | test (j : Fin 32)
  | nodeResult
  | endpointResult
  | refresh (j : Fin 32)
  | advance
  | leave

inductive Op where
  | body (kind : Local)
  | node (j : Fin 32)
  | endpoint (j : Fin 32)
  | message (j : Fin 32)
  | send (j : Fin 32)
  | nonce (j : Fin 32)

inductive Phase where
  | entry
  | inspect (index : Nat)
  | test (j : Fin 32)
  | node (j : Fin 32)
  | nodeResult (j : Fin 32)
  | endpoint (j : Fin 32)
  | endpointResult (j : Fin 32)
  | ready (j : Fin 32)
  | formatted (j : Fin 32)
  | sent (j : Fin 32)
  | stored (j : Fin 32)
  | next (j : Fin 32)
  | done

def active (l : Layout) (m : Memory) (k : Fin 32) := eligible m l (record l k.val).base

inductive Edge (l : Layout) (m : Memory) (k : Fin 32) : Phase → Op → Phase → Prop where
  | enter : Edge l m k .entry (.body .enter) (.inspect 0)
  | self (j : Fin 32) (eq : (record l j.val).base = (record l k.val).base)
      (skip : active l m k j.val = false) :
      Edge l m k (.inspect j.val) (.body .self) (.next j)
  | other (j : Fin 32) (ne : (record l j.val).base ≠ (record l k.val).base) :
      Edge l m k (.inspect j.val) (.body .self) (.test j)
  | idle (j : Fin 32) (state : marker m l j.val ≠ 1) (skip : active l m k j.val = false) :
      Edge l m k (.test j) (.body (.test j)) (.next j)
  | waiting (j : Fin 32) (state : marker m l j.val = 1) :
      Edge l m k (.test j) (.body (.test j)) (.node j)
  | node (j : Fin 32) : Edge l m k (.node j) (.node j) (.nodeResult j)
  | different (j : Fin 32) (eq : pair m l j k 0 = 0) (skip : active l m k j.val = false) :
      Edge l m k (.nodeResult j) (.body .nodeResult) (.next j)
  | same (j : Fin 32) (eq : pair m l j k 0 = 1) :
      Edge l m k (.nodeResult j) (.body .nodeResult) (.endpoint j)
  | endpoint (j : Fin 32) : Edge l m k (.endpoint j) (.endpoint j) (.endpointResult j)
  | moved (j : Fin 32) (eq : pair m l j k 72 = 0) (skip : active l m k j.val = false) :
      Edge l m k (.endpointResult j) (.body .endpointResult) (.next j)
  | matchPeer (j : Fin 32) (eq : pair m l j k 72 = 1) (emit : active l m k j.val = true) :
      Edge l m k (.endpointResult j) (.body .endpointResult) (.ready j)
  | format (j : Fin 32) : Edge l m k (.ready j) (.message j) (.formatted j)
  | send (j : Fin 32) : Edge l m k (.formatted j) (.send j) (.sent j)
  | nonce (j : Fin 32) : Edge l m k (.sent j) (.nonce j) (.stored j)
  | refresh (j : Fin 32) : Edge l m k (.stored j) (.body (.refresh j)) (.next j)
  | advance (j : Fin 32) : Edge l m k (.next j) (.body .advance) (.inspect (j.val+1))
  | leave : Edge l m k (.inspect 32) (.body .leave) .done

def visit (l : Layout) (m : Memory) (k j : Fin 32) : List Op :=
  .body .self ::
  if (record l j.val).base = (record l k.val).base then [] else
  .body (.test j) ::
  if marker m l j.val = 1 then
    .node j :: .body .nodeResult ::
    if pair m l j k 0 = 1 then
      .endpoint j :: .body .endpointResult ::
      if pair m l j k 72 = 1 then [.message j,.send j,.nonce j,.body (.refresh j)] else []
    else []
  else []

def visits (l : Layout) (m : Memory) (k : Fin 32) : Nat → List Op
  | 0 => []
  | n+1 => visits l m k n ++ if h : n < 32 then visit l m k ⟨n,h⟩ ++ [.body .advance] else []

def script (l : Layout) (m : Memory) (k : Fin 32) :=
  .body .enter :: (visits l m k 32 ++ [.body .leave])

variable {l : Layout} {m : Memory} {k : Fin 32}

theorem selected (j : Fin 32) :
    active l m k j.val = true ↔
      (record l j.val).base ≠ (record l k.val).base ∧ marker m l j.val = 1 ∧
      pair m l j k 0 = 1 ∧ pair m l j k 72 = 1 := by
  simp only [active,eligible,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,identity,endpoint,and_assoc]

theorem visit_path (l : Layout) (m : Memory) (k j : Fin 32) :
    Path (Edge l m k) (.inspect j.val) (visit l m k j) (.next j) := by
  have miss (h : ¬ active l m k j.val = true) : active l m k j.val = false := by
    cases e : active l m k j.val <;> simp_all
  unfold visit
  split
  · rename_i eq
    exact .single (.self j eq (miss fun yes => (selected j |>.mp yes).1 eq))
  · rename_i ne
    refine .cons (.other j ne) ?_
    split
    · rename_i waiting
      refine .cons (.waiting j waiting) (.cons (.node j) ?_)
      split
      · rename_i id
        refine .cons (.same j id) (.cons (.endpoint j) ?_)
        split
        · rename_i ep
          have yes := (selected (k := k) (l := l) (m := m) j).mpr ⟨ne,waiting,id,ep⟩
          exact .cons (.matchPeer j ep yes) (.cons (.format j) (.cons (.send j)
            (.cons (.nonce j) (.cons (.refresh j) (.nil _)))))
        · rename_i diff
          have no := miss fun yes => diff ((selected j).mp yes).2.2.2
          have zero : pair m l j k 72 = 0 := (compared _ _ _).resolve_right diff
          exact .single (.moved j zero no)
      · rename_i diff
        have no := miss fun yes => diff ((selected j).mp yes).2.2.1
        have zero : pair m l j k 0 = 0 := (compared _ _ _).resolve_right diff
        exact .single (.different j zero no)
    · rename_i idle
      exact .single (.idle j idle (miss fun yes => idle ((selected j).mp yes).2.1))

theorem visits_path {n : Nat} (fit : n ≤ 32) :
    Path (Edge l m k) (.inspect 0) (visits l m k n) (.inspect n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    rw [visits,dif_pos (show n < 32 from fit)]
    exact (ih (by omega)).append ((visit_path l m k ⟨n,fit⟩).append (.single (.advance ⟨n,fit⟩)))

theorem program_path (l : Layout) (m : Memory) (k : Fin 32) :
    Path (Edge l m k) .entry (script l m k) .done :=
  .cons .enter ((visits_path (Nat.le_refl 32)).append (.single .leave))

theorem visits_length (l : Layout) (m : Memory) (k : Fin 32) (n : Nat) :
    (visits l m k n).length ≤ 11*n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [visits,List.length_append]
    split
    · unfold visit
      split_ifs <;> simp only [List.length_append,List.length_cons,List.length_nil] <;> omega
    · simp only [List.length_nil]; omega

theorem steps (l : Layout) (m : Memory) (k : Fin 32) : (script l m k).length ≤ 354 := by
  simp only [script,List.length_cons,List.length_append,List.length_nil]
  have := visits_length l m k 32
  omega

end Discv5.RequestsResend
