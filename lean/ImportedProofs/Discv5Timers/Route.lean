import ImportedProofs.Discv5Timers.Flow

namespace Discv5.Timers
open RequestDispatch

variable {i : Input} {a : Bool} {n : Nat}

theorem requests_path (le : n ≤ 32) :
    Path (Edge i a) (some (.check 0)) ((List.range n).flatMap (inspect i)) (some (requestPoint n)) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have lt : n < 32 := le
    have prior := ih (Nat.le_of_lt lt)
    rw [requestPoint,if_pos lt] at prior
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    apply prior.append
    unfold inspect
    split
    · rename_i due
      exact .cons (.expired n lt due) (.cons (.retire n lt due) (.single (.nextRequest n lt)))
    · rename_i keep
      exact .cons (.skip n lt keep) (.single (.nextRequest n lt))

theorem scan_path (le : n ≤ NodeFind.slotCount) :
    Path (Edge i a) (some (.scan 0)) ((List.range n).map Op.scan) (some (peerPoint n)) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have lt : n < NodeFind.slotCount := le
    have prior := ih (Nat.le_of_lt lt)
    rw [peerPoint,if_pos lt] at prior
    rw [List.range_succ,List.map_append,List.map_singleton]
    exact prior.append (.single (.scan n lt))

theorem peer_path (i : Input) (a : Bool) :
    Path (Edge i a) (some .testPeer) (checkPeer i a) (some .checkRefresh) := by
  unfold checkPeer
  cases hit : oldest i NodeFind.slotCount with
  | none => exact .single (.absent hit)
  | some j =>
    cases a with
    | false => exact .cons (.found j hit) (.cons (.ping j hit) (.single (.busy j rfl)))
    | true => exact .cons (.found j hit) (.cons (.ping j hit) (.cons (.ok j rfl) (.single (.pending j rfl))))

theorem peers_path (i : Input) (a : Bool) :
    Path (Edge i a) (some .checkPing) (peers i a) (some .checkRefresh) := by
  unfold peers
  split
  · rename_i due
    have head : Path (Edge i a) (some .checkPing) [.checkPing,.armPing] (some (.scan 0)) :=
      .cons (.due due) (.single .armPing)
    exact (head.append (scan_path (Nat.le_refl _))).append (peer_path i a)
  · exact .single (.later (by assumption))

theorem refresh_path (i : Input) (a : Bool) :
    Path (Edge i a) (some .checkRefresh) (replenish i) (some .lookups) := by
  unfold replenish
  split
  · exact .cons (.refresh (by assumption)) (.cons .armRefresh (.single .start))
  · exact .single (.waitRefresh (by assumption))

theorem lookups_path (le : n ≤ 4) :
    Path (Edge i a) (some (.advance 0)) ((List.range n).flatMap progress) (some (lookupPoint n)) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have lt : n < 4 := le
    have prior := ih (Nat.le_of_lt lt)
    rw [lookupPoint,if_pos lt] at prior
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    exact prior.append (.cons (.advance n lt) (.single (.nextLookup n lt)))

theorem route_path (i : Input) (a : Bool) :
    Path (Edge i a) (some .enter) (route i a) none := by
  have e : Path (Edge i a) (some .enter) [.enter] (some (.check 0)) := .single .enter
  have r := e.append (requests_path (Nat.le_refl 32))
  have p := (r.append (peers_path i a)).append (refresh_path i a)
  have l := (p.append (.single .lookups)).append (lookups_path (Nat.le_refl 4))
  exact l.append (.single .leave)

end Discv5.Timers
