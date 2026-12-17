import ImportedProofs.Discv5RequestStart.Finish
import ImportedProofs.Discv5RequestDispatch.Chain

namespace Discv5.RequestStart
open RequestDispatch
open SendMessage (Layout Word Input)
open Arm64 (Memory)
open PacketEncode (SameBytes Bytes)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

inductive Local where
  | enter
  | test (index : Nat)
  | advance
  | fill (index : Fin 32)
  | full
  | found

inductive Op where
  | body (kind : Local)
  | clear (index : Fin 32)
  | node (index : Fin 32)
  | message (index : Fin 32)
  | send (index : Fin 32)
  | nonce (index : Fin 32)

inductive Phase where
  | entry
  | inspect (index : Nat)
  | busy (j : Fin 32)
  | free (j : Fin 32)
  | clear (j : Fin 32)
  | copied (j : Fin 32)
  | ready (j : Fin 32)
  | formatted (j : Fin 32)
  | sent (j : Fin 32)
  | stored (j : Fin 32)
  | done

inductive Edge (l : Layout) (m : Memory) : Phase → Op → Phase → Prop where
  | enter : Edge l m .entry (.body .enter) (.inspect 0)
  | skip (j : Fin 32) (active : marker m l j.val ≠ 0) :
      Edge l m (.inspect j.val) (.body (.test j.val)) (.busy j)
  | advance (j : Fin 32) : Edge l m (.busy j) (.body .advance) (.inspect (j.val+1))
  | full (all : vacant l m = none) : Edge l m (.inspect 32) (.body .full) .done
  | choose (j : Fin 32) (hit : vacant l m = some j.val) :
      Edge l m (.inspect j.val) (.body (.test j.val)) (.free j)
  | clear (j : Fin 32) : Edge l m (.free j) (.clear j) (.clear j)
  | copy (j : Fin 32) : Edge l m (.clear j) (.node j) (.copied j)
  | fill (j : Fin 32) : Edge l m (.copied j) (.body (.fill j)) (.ready j)
  | format (j : Fin 32) : Edge l m (.ready j) (.message j) (.formatted j)
  | send (j : Fin 32) : Edge l m (.formatted j) (.send j) (.sent j)
  | nonce (j : Fin 32) : Edge l m (.sent j) (.nonce j) (.stored j)
  | found (j : Fin 32) : Edge l m (.stored j) (.body .found) .done

def skipped (n : Nat) : List Op := (List.range n).flatMap fun j => [.body (.test j),.body .advance]

def claim (j : Fin 32) : List Op :=
  [.body (.test j.val),.clear j,.node j,.body (.fill j),.message j,.send j,.nonce j,.body .found]

def script (l : Layout) (m : Memory) : List Op :=
  .body .enter :: (match vacant l m with
    | none => skipped 32 ++ [.body .full]
    | some p => if h : p < 32 then skipped p ++ claim ⟨p,h⟩ else [])

variable {l : Layout} {m : Memory}

theorem skip_path {n : Nat} (fit : n ≤ 32) (prev : ∀ z < n, marker m l z ≠ 0) :
    Path (Edge l m) (.inspect 0) (skipped n) (.inspect n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have tail : Path (Edge l m) (.inspect n) [.body (.test n),.body .advance] (.inspect (n+1)) :=
      .cons (.skip ⟨n,fit⟩ (prev n (by omega))) (.cons (.advance ⟨n,fit⟩) (.nil _))
    have prefixRun := (ih (by omega) (fun z hz => prev z (by omega))).append tail
    simpa only [skipped,List.range_succ,List.flatMap_append,List.flatMap_singleton] using prefixRun

theorem program_path (l : Layout) (m : Memory) :
    Path (Edge l m) .entry (script l m) .done := by
  unfold script
  refine .cons .enter ?_
  cases found : vacant l m with
  | none =>
    exact (skip_path (Nat.le_refl 32) (busy found)).append (.single (.full found))
  | some z =>
    obtain ⟨fit,_,prior⟩ := first_free found
    simp only [dif_pos fit]
    let j : Fin 32 := ⟨z,fit⟩
    apply (skip_path (Nat.le_of_lt fit) prior).append
    exact .cons (.choose j found) (.cons (.clear j) (.cons (.copy j) (.cons (.fill j)
      (.cons (.format j) (.cons (.send j) (.cons (.nonce j) (.cons (.found j) (.nil _))))))))

theorem skipped_length (n : Nat) : (skipped n).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [skipped,List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,
      List.length_cons,List.length_nil] at *
    omega

theorem steps (l : Layout) (m : Memory) : (script l m).length ≤ 71 := by
  unfold script
  cases found : vacant l m with
  | none => rw [List.length_cons,List.length_append,skipped_length]; decide
  | some z =>
    have fit := (first_free found).1
    simp only [dif_pos fit,List.length_cons,List.length_append,skipped_length,claim,List.length_nil]
    omega

end Discv5.RequestStart
