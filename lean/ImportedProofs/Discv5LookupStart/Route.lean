import ImportedProofs.Discv5LookupStart.Plan

namespace Discv5.LookupStart
open RequestDispatch

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

inductive Phase where
  | entry
  | search (n : Nat)
  | occupied (j : Fin 4)
  | finish
  | found (slot : Fin 4)
  | cleared (slot : Fin 4)
  | copied (slot : Fin 4)
  | scan (slot : Fin 4) (n : Nat)
  | insert (slot : Fin 4) (pos : Nat)
  | next (slot : Fin 4) (pos : Nat)
  | leave
  | done

inductive Edge (i : Input) : Phase → Op → Phase → Prop where
  | enter : Edge i .entry (.body .enter) (.search 0)
  | skip (j : Fin 4) (live : i.active j ≠ 0) :
      Edge i (.search j.val) (.body (.inspect j.val)) (.occupied j)
  | advance (j : Fin 4) : Edge i (.occupied j) (.body .advance) (.search (j.val+1))
  | done (full : vacant i = none) : Edge i (.search 4) .done .finish
  | full : Edge i .finish (.body .full) .leave
  | found (j : Fin 4) (hit : vacant i = some j) :
      Edge i (.search j.val) (.body (.inspect j.val)) (.found j)
  | clear (j : Fin 4) : Edge i (.found j) (.clear j) (.cleared j)
  | copy (j : Fin 4) : Edge i (.cleared j) (.copy j) (.copied j)
  | activate (j : Fin 4) : Edge i (.copied j) (.body (.activate j)) (.scan j 0)
  | empty (j : Fin 4) (n : Nat) (bound : n < NodeFind.slotCount)
      (miss : (i.nodes n).marker ≠ 1) :
      Edge i (.scan j n) (.body (.member n)) (.next j n)
  | member (j : Fin 4) (n : Nat) (bound : n < NodeFind.slotCount)
      (hit : (i.nodes n).marker = 1) :
      Edge i (.scan j n) (.body (.member n)) (.insert j n)
  | insert (j : Fin 4) (n : Nat) (bound : n < NodeFind.slotCount)
      (hit : (i.nodes n).marker = 1) :
      Edge i (.insert j n) (.insert j n) (.next j n)
  | step (j : Fin 4) (n : Nat) (bound : n < NodeFind.slotCount) :
      Edge i (.next j n) (.body .step) (.scan j (n+1))
  | launch (j : Fin 4) : Edge i (.scan j NodeFind.slotCount) (.advance j) .leave
  | leave : Edge i .leave (.body .leave) .done

theorem search_path (i : Input) (n : Nat) (size : n ≤ 4)
    (live : ∀ j : Fin 4, j.val < n → i.active j ≠ 0) :
    Path (Edge i) (.search 0) (passed n) (.search n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    let j : Fin 4 := ⟨n,size⟩
    rw [show passed (n+1) = passed n ++ [.body (.inspect n),.body .advance] by
      simp [passed,List.range_succ]]
    exact Path.append
      (ih (by omega) (fun k small => live k (by omega)))
      (.cons (.skip j (live j (Nat.lt_succ_self _))) (.single (.advance j)))

theorem scan_path (i : Input) (slot : Fin 4) (n : Nat) (size : n ≤ NodeFind.slotCount) :
    Path (Edge i) (.scan slot 0) (members i slot n) (.scan slot n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    rw [members_next]
    apply Path.append (ih (by omega))
    unfold visit
    split
    · rename_i hit
      exact .cons (.member slot n size hit) (.cons (.insert slot n size hit) (.single (.step slot n size)))
    · rename_i miss
      exact .cons (.empty slot n size miss) (.single (.step slot n size))

theorem program_path (i : Input) : Path (Edge i) .entry (route i) .done := by
  unfold route
  apply Path.cons .enter
  cases eq : vacant i with
  | none =>
    exact (search_path i 4 (Nat.le_refl _) (fun j _ => (vacant_none i).mp eq j)).append
      (.cons (.done eq) (.cons .full (.single .leave)))
  | some slot =>
    have found : Path (Edge i) (.search slot.val)
        [.body (.inspect slot.val),.clear slot,.copy slot,.body (.activate slot)] (.scan slot 0) :=
      .cons (.found slot eq) (.cons (.clear slot) (.cons (.copy slot) (.single (.activate slot))))
    have prefixRun := search_path i slot.val (Nat.le_of_lt slot.isLt) (vacant_first eq).2
    exact ((prefixRun.append found).append (scan_path i slot _ (Nat.le_refl _))).append
      (.cons (.launch slot) (.single .leave))

end Discv5.LookupStart
