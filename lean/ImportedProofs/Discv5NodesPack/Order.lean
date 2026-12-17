import ImportedProofs.Discv5NodesPack.Frame

namespace Discv5.NodesPack
open NodesSend (Request)
open SendMessage (Word Input Layout Functional Accounted)
open Arm64 (Memory)

variable {flag : Word} {r R : Request} {i I : Input} {n k : Nat}

def emission (I : Input) (R : Request) : Op → Option (Request × Input)
  | .emit n g => some (g,feed I R n)
  | _ => none

def orders (flag : Word) (r : Request) (i : Input) :=
  if flag = 0 then [] else (reference r).zip (batch i (reference r))

theorem group_order (link : Connected flag R I n r i) (h : Ready r) :
    (group flag n r).filterMap (emission I R) =
      if flag = 0 then [] else [(packet r,prepare i (packet r))] := by
  have scans (j : Nat) : (accepts r j).filterMap (emission I R) = [] := by
    induction j with
    | zero => rfl
    | succ j ih =>
      unfold accepts at *
      rw [List.range_succ,List.map_append,List.filterMap_append,ih]
      simp only [List.map_cons,List.map_nil]
      split <;> rfl
  have last : emission I R (close r) = none := by
    unfold close
    split <;> rfl
  have localOp (p) : emission I R (.localOps p) = none := rfl
  simp only [group,List.filterMap_append,scans,List.filterMap_cons,last,localOp,
    List.filterMap_nil,List.nil_append,List.append_nil]
  split
  · rfl
  · rename_i nz
    simp [emission,head_feed h link nz]

theorem round_order (link : Connected flag R I n r i) (h : Ready r) (fuel : r.records.length ≤ k) :
    (rounds flag n r k).filterMap (emission I R) = orders flag r i := by
  induction k generalizing r i n with
  | zero =>
    have e : (rest r).records = [] := by
      by_contra more
      have := strict_progress h more
      omega
    rw [rounds,group_order link h,orders,first_group h,e]
    split <;> rfl
  | succ k ih =>
    rw [rounds,List.filterMap_append,group_order link h,orders,first_group h]
    by_cases e : (rest r).records = []
    · rw [e]
      split <;> rfl
    · have ne : ¬ (rest r).records.isEmpty = true := fun eq => e (List.isEmpty_iff.mp eq)
      have dec := strict_progress h e
      rw [if_neg ne,if_neg ne,ih (tail_feed h link e) (rest_ready h) (by omega)]
      unfold orders next
      split <;> rfl

theorem script_order (h : Ready r) (i : Input) (flag : Word) :
    (script flag r).filterMap (emission i r) = orders flag r i := by
  have all := round_order (flag := flag) (I := i) (R := r) (n := 0)
    (i := i) (fun _ => rfl) h (Nat.le_refl _)
  simp [script,emission,List.filterMap_append,all]

/-- Intervening wrapper instructions preserve the entire caller data region.
    Each listed request has a separate queue and session transition. -/
inductive Settlement (l : Layout) : List (Request × Input) → Memory → Memory → Prop where
  | done {m t} (unchanged : Unchanged l m t) : Settlement l [] m t
  | next {g x xs m u v t} (unchanged : Unchanged l m u)
      (encoded : (NodesSend.message g).encode.map MsgFinish.nativeBytes =
        .ok (MsgFinish.nativeBytes x.plaintext))
      (out : Functional l x u v) (account : Accounted l x u v)
      (tail : Settlement l xs v t) : Settlement l ((g,x)::xs) m t

theorem Settlement.prepend {l : Layout} {m n t : Memory} {xs}
    (same : Unchanged l m n) (h : Settlement l xs n t) : Settlement l xs m t := by
  cases h with
  | done last => exact .done (same.trans last)
  | next first enc out acc tail => exact .next (same.trans first) enc out acc tail

end Discv5.NodesPack
