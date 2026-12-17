import ImportedProofs.Discv5OnFindNode.Flow

namespace Discv5.OnFindNode
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open SendMessage (Word Layout)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

def addSlot (i : Input) (d j : Nat) (ys : List Selector) :=
  if matchesDistance i.table d j then ys ++ [.member j] else ys

def slotOps (i : Input) (d j count : Nat) : List Op :=
  .body (.marker j) ::
  if (i.table.slots j).marker = 1 then .body (.live j) ::
    if (i.table.slots j).live = 0 then []
    else .distance j :: .body .matchId ::
      if distance i j = d then [.body (.put count)] else []
  else []

theorem slot_bound (i : Input) (d j count : Nat) :
    (slotOps i d j count).length ≤ 5 := by
  unfold slotOps
  (repeat' split) <;> simp

theorem addSlot_size (i : Input) (d j : Nat) (ys : List Selector) (room : ys.length < 16) :
    (addSlot i d j ys).length ≤ 16 := by
  unfold addSlot
  split
  · simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  · exact Nat.le_of_lt room

theorem slot_path (i : Input) (ds : List Nat) (n : Nat) (ys : List Selector) (d j : Nat) :
    Path (Edge i) (.marker ds n ys d j) (slotOps i d j ys.length)
      (.step ds n (addSlot i d j ys) d j) := by
  unfold slotOps addSlot
  split
  · rename_i member
    apply Path.cons (.member ds n ys d j member)
    split
    · rename_i stale
      simp only [matchesDistance,stale,bne_self_eq_false,Bool.and_false,Bool.false_and,Bool.false_eq_true,if_false]
      exact .single (.stale ds n ys d j stale)
    · rename_i live
      apply Path.cons (.live ds n ys d j live)
      apply Path.cons (.distance ds n ys d j)
      split
      · rename_i same
        have hit : matchesDistance i.table d j = true := by
          simp [matchesDistance,member,← same,distance]
          exact live
        rw [if_pos hit]
        exact .cons (.matchId ds n ys d j same) (.single (.put ds n ys d j))
      · rename_i diff
        have miss : matchesDistance i.table d j = false := by
          simp [matchesDistance,show LogDistance.reference i.table.localId (i.table.slots j).id ≠ d from diff]
        rw [if_neg (by simp [miss])]
        exact .single (.mismatch ds n ys d j diff)
  · rename_i skip
    have miss : matchesDistance i.table d j = false := by
      simp [matchesDistance]
      exact fun hit => (skip hit).elim
    rw [if_neg (by simp [miss])]
    exact .single (.skip ds n ys d j skip)

def scanOps (i : Input) (d j : Nat) (ys : List Selector) : Nat → List Op
  | 0 => [.body .done]
  | k+1 => .body .slotRoom ::
    if ys.length = 16 then []
    else slotOps i d j ys.length ++ .body .step :: scanOps i d (j+1) (addSlot i d j ys) k

def remaining (i : Input) (d j k : Nat) :=
  ((List.range' j k).filter (matchesDistance i.table d)).map Selector.member

def scanStart (ds : List Nat) (n : Nat) (ys : List Selector) (d j : Nat) : Nat → Phase
  | 0 => .done ds n ys
  | _+1 => .scan ds n ys d j

theorem scan_bound (i : Input) (d j : Nat) (ys : List Selector) (k : Nat) :
    (scanOps i d j ys k).length ≤ 7*k + 1 := by
  induction k generalizing j ys with
  | zero => simp [scanOps]
  | succ k ih =>
    have slot := slot_bound i d j ys.length
    have tail := ih (j+1) (addSlot i d j ys)
    rw [scanOps]
    split <;> simp only [List.length_cons,List.length_append,List.length_nil] <;> omega

theorem advance_slots (i : Input) (d j k : Nat) (ys : List Selector) :
    ys ++ remaining i d j (k+1) = addSlot i d j ys ++ remaining i d (j+1) k := by
  unfold remaining addSlot
  rw [List.range'_succ,List.filter_cons]
  split <;> simp

theorem scan_path (i : Input) (ds : List Nat) (n : Nat) (ys : List Selector) (d j k : Nat)
    (size : ys.length ≤ 16) (stop : j+k = 442) :
    Path (Edge i) (scanStart ds n ys d j k) (scanOps i d j ys k)
      (.results ds n ((ys ++ remaining i d j k).take 16)) := by
  induction k generalizing j ys with
  | zero =>
    rw [show remaining i d j 0 = [] from rfl,List.append_nil,List.take_of_length_le size]
    exact .single (.done ds n ys)
  | succ k ih =>
    rw [scanStart,scanOps]
    split
    · rename_i full
      rw [List.take_append_of_le_length (Nat.le_of_eq full.symm),List.take_of_length_le size]
      exact .single (.capped ds n ys d j full)
    · rename_i openSlot
      have room := Nat.lt_of_le_of_ne size openSlot
      apply Path.cons (.scan ds n ys d j room)
      rw [advance_slots]
      apply Path.append (slot_path i ds n ys d j)
      have tail := ih (addSlot i d j ys) (j+1) (addSlot_size i d j ys room) (by omega)
      apply Path.cons _ tail
      cases k with
      | zero => exact .last _ _ _ _ _ (by omega)
      | succ k => exact .step _ _ _ _ _ (by omega)

end Discv5.OnFindNode
