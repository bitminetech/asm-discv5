import ImportedProofs.Discv5RequestEnd.Plan

namespace Discv5.RequestEnd
open RequestDispatch

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

inductive Phase where
  | entry
  | dispatch
  | find
  | check
  | capture (j : Nat)
  | good (j : Nat)
  | bad (j : Nat)
  | remove (j : Nat)
  | removed
  | lookup
  | locate
  | search
  | found
  | respond (j : Nat)
  | advance (a : Option Nat)
  | leave
  | done

inductive Edge (i : Input) : Phase → Op → Phase → Prop where
  | enter : Edge i .entry (.body .enter) .dispatch
  | checking (purpose : i.purpose = 2) : Edge i .dispatch (.body .dispatch) .find
  | other (purpose : i.purpose ≠ 2) : Edge i .dispatch (.body .dispatch) .lookup
  | find : Edge i .find .find .check
  | missing (miss : peer i = none) : Edge i .check (.body .check) .leave
  | present (j : Nat) (hit : peer i = some j) : Edge i .check (.body .check) (.capture j)
  | success (j : Nat) (ok : i.success ≠ 0) :
      Edge i (.capture j) (.body (.capture j)) (.good j)
  | failure (j : Nat) (err : i.success = 0) :
      Edge i (.capture j) (.body (.capture j)) (.bad j)
  | good (j : Nat) : Edge i (.good j) (.body (.good j)) .leave
  | retain (j : Nat) (keep : ¬ dropPeer (i.peers j)) :
      Edge i (.bad j) (.body (.bad j)) .leave
  | evict (j : Nat) (discard : dropPeer (i.peers j)) :
      Edge i (.bad j) (.body (.bad j)) (.remove j)
  | remove (j : Nat) : Edge i (.remove j) (.remove j) .removed
  | removed : Edge i .removed (.body .removed) .leave
  | ignore (other : i.purpose ≠ 1) : Edge i .lookup (.body .lookup) .leave
  | lookup (purpose : i.purpose = 1) : Edge i .lookup (.body .lookup) .locate
  | idle (inactive : i.lookup.active = 0) : Edge i .locate (.body .locate) .leave
  | locate (active : i.lookup.active ≠ 0) : Edge i .locate (.body .locate) .search
  | search : Edge i .search .search .found
  | absent (miss : candidate i = none) : Edge i .found (.body .found) (.advance none)
  | found (j : Nat) (hit : candidate i = some j) : Edge i .found (.body .found) (.respond j)
  | respond (j : Nat) : Edge i (.respond j) (.body (.respond j)) (.advance (some j))
  | advance (a : Option Nat) : Edge i (.advance a) (.advance a) .leave
  | leave : Edge i .leave (.body .leave) .done

theorem check_path (i : Input) :
    Path (Edge i) .check (.body .check :: peerOps i (peer i)) .leave := by
  cases hit : peer i with
  | none => exact .single (.missing hit)
  | some j =>
    apply Path.cons (.present j hit)
    simp only [peerOps]
    split
    · rename_i ok
      exact .cons (.success j ok) (.single (.good j))
    · rename_i err
      apply Path.cons (.failure j (Classical.byContradiction err))
      split
      · rename_i discard
        exact .cons (.evict j discard) (.cons (.remove j) (.single .removed))
      · rename_i keep
        exact .single (.retain j keep)

theorem lookup_path (i : Input) :
    Path (Edge i) .lookup (.body .lookup :: lookupOps i) .leave := by
  unfold lookupOps
  split
  · rename_i purpose
    apply Path.cons (.lookup purpose)
    split
    · rename_i active
      apply Path.cons (.locate active)
      apply Path.cons .search
      cases hit : candidate i with
      | none => exact .cons (.absent hit) (.single (.advance none))
      | some j =>
        exact .cons (.found j hit) (.cons (.respond j) (.single (.advance (some j))))
    · rename_i idle
      exact .single (.idle (Classical.byContradiction idle))
  · rename_i other
    exact .single (.ignore other)

theorem program_path (i : Input) : Path (Edge i) .entry (route i) .done := by
  unfold route
  apply Path.cons .enter
  split
  · rename_i checking
    exact .cons (.checking checking)
      (Path.append (.cons .find (check_path i)) (.single .leave))
  · rename_i other
    exact .cons (.other other) ((lookup_path i).append (.single .leave))

end Discv5.RequestEnd
