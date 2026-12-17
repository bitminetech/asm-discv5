import ImportedProofs.Discv5RequestsResend.Route

namespace Discv5.RequestsResend
open RequestDispatch
open SendMessage (Layout Word Input)
open Arm64 (Memory)
open PacketEncode (SameBytes Bytes)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

open NodesPack (after)

def evolve (m : Memory) (l : Layout) (i : Input) : List Nat → Input
  | [] => i
  | j::js => evolve m l (after (send m l i j).input) js

def indices (l : Layout) (m : Memory) (k : Fin 32) (n : Nat) :=
  (List.range n).filter (active l m k)

def feed (l : Layout) (m : Memory) (k : Fin 32) (i : Input) (n : Nat) :=
  evolve m l i (indices l m k n)

def orders (l : Layout) (m : Memory) (k : Fin 32) (i : Input) (n : Nat) :=
  run m l i (indices l m k n)

def issue (l : Layout) (m : Memory) (k : Fin 32) (i : Input) (j : Fin 32) :=
  send m l (feed l m k i j.val) j.val

variable {l : Layout} {m : Memory} {i : Input} {k j : Fin 32} {n : Nat}

theorem evolve_append (js : List Nat) (idx : Nat) :
    evolve m l i (js ++ [idx]) = after (send m l (evolve m l i js) idx).input := by
  induction js generalizing i with
  | nil => rfl
  | cons j js ih => rw [List.cons_append,evolve,evolve]; exact ih

theorem run_append (js : List Nat) (idx : Nat) :
    run m l i (js ++ [idx]) = run m l i js ++ [send m l (evolve m l i js) idx] := by
  induction js generalizing i with
  | nil => rfl
  | cons j js ih =>
    rw [List.cons_append,run,run,List.cons_append,evolve,ih]

theorem skip_indices (no : active l m k n = false) : indices l m k (n+1) = indices l m k n := by
  simp [indices,List.range_succ,no]

theorem add_index (yes : active l m k n = true) :
    indices l m k (n+1) = indices l m k n ++ [n] := by
  simp [indices,List.range_succ,yes]

theorem feed_next (yes : active l m k j.val = true) :
    feed l m k i (j.val+1) = after (issue l m k i j).input := by
  rw [feed,add_index yes,evolve_append]
  rfl

theorem ordered_next (yes : active l m k j.val = true) :
    orders l m k i (j.val+1) = orders l m k i j.val ++ [issue l m k i j] := by
  rw [orders,add_index yes,run_append]
  rfl

def emission (l : Layout) (m : Memory) (k : Fin 32) (i : Input) : Op → Option Emission
  | .send j => some (issue l m k i j)
  | _ => none

theorem visit_emission (j : Fin 32) :
    (visit l m k j).filterMap (emission l m k i) =
      if active l m k j.val then [issue l m k i j] else [] := by
  unfold visit
  simp only [selected]
  split <;> rename_i h
  · simp [emission,h]
  · split <;> rename_i w
    · split <;> rename_i a
      · split <;> rename_i b
        · rw [if_pos ⟨h,w,a,b⟩]; rfl
        · rw [if_neg (fun y => b y.2.2.2)]; rfl
      · rw [if_neg (fun y => a y.2.2.1)]; rfl
    · rw [if_neg (fun y => w y.2.1)]; rfl

theorem visits_order (i : Input) (fit : n ≤ 32) :
    (visits l m k n).filterMap (emission l m k i) = orders l m k i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [visits,dif_pos (show n < 32 from fit),List.filterMap_append,List.filterMap_append,
      visit_emission,ih (by omega)]
    cases eq : active l m k n with
    | false =>
      have same : orders l m k i (n+1) = orders l m k i n := by rw [orders,skip_indices eq]; rfl
      rw [same]
      simp [emission]
    | true =>
      rw [ordered_next (j := ⟨n,fit⟩) eq]
      simp [emission]

theorem script_order (l : Layout) (m : Memory) (k : Fin 32) (i : Input) :
    (script l m k).filterMap (emission l m k i) = reference m l i (record l k.val).base := by
  rw [script,List.filterMap_cons,List.filterMap_append,visits_order _ (Nat.le_refl 32)]
  change orders l m k i 32 ++ [] = _
  rw [List.append_nil]
  rfl

end Discv5.RequestsResend
