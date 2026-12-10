import Reference.Discv5SetEndpoint

namespace Discv5.SetEndpoint

abbrev Row := Discv5.EntrySet.Entry
open Discv5.EntrySet

def KeyBefore (a b : Row) : Prop :=
  EthLib.Networking.Enr.keyLt a.enrPair.1 b.enrPair.1

theorem key_before (a b : Row) : KeyBefore a b ↔ a.key < b.key := by
  simp [KeyBefore,EthLib.Networking.Enr.keyLt,Discv5.EntrySet.Entry.enrPair]

theorem key_trichotomy (a b : List UInt8) : a < b ∨ a = b ∨ b < a := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact Or.inr (Or.inl rfl)
    | cons x xs => exact Or.inl .nil
  | cons x xs ih =>
    cases b with
    | nil => exact Or.inr (Or.inr .nil)
    | cons y ys =>
      rcases Nat.lt_trichotomy x.toNat y.toNat with h | h | h
      · exact Or.inl (.rel (UInt8.lt_iff_toNat_lt.mpr h))
      · have xy : x = y := UInt8.toNat_inj.mp h
        subst y
        rcases ih ys with lt | same | gt
        · exact Or.inl (.cons lt)
        · exact Or.inr (Or.inl (congrArg (List.cons x) same))
        · exact Or.inr (Or.inr (.cons gt))
      · exact Or.inr (Or.inr (.rel (UInt8.lt_iff_toNat_lt.mpr h)))

theorem key_trans {a b c : Row} (ab : KeyBefore a b) (bc : KeyBefore b c) : KeyBefore a c :=
  (key_before _ _).mpr (List.lt_trans ((key_before _ _).mp ab) ((key_before _ _).mp bc))

def upsert (fresh : Row) (room : Bool) : List Row → List Row
  | [] => if room then [fresh] else []
  | head :: tail =>
    if head.key < fresh.key then head :: upsert fresh room tail
    else if head.key = fresh.key then fresh :: tail
    else if room then fresh :: head :: tail else head :: tail

theorem upsert_members {fresh : Row} {room : Bool} {rows : List Row} {e : Row}
    (mem : e ∈ upsert fresh room rows) : e = fresh ∨ e ∈ rows := by
  induction rows with
  | nil =>
    cases room
    · simp [upsert] at mem
    · simp [upsert] at mem
      exact Or.inl mem
  | cons hd tl ih =>
    by_cases less : hd.key < fresh.key
    · rw [upsert, if_pos less, List.mem_cons] at mem
      rcases mem with same | below
      · exact Or.inr (List.mem_cons.mpr (Or.inl same))
      · rcases ih below with same | old
        · exact Or.inl same
        · exact Or.inr (List.mem_cons.mpr (Or.inr old))
    · by_cases equal : hd.key = fresh.key
      · rw [upsert, if_neg less, if_pos equal, List.mem_cons] at mem
        exact mem.imp_right (fun old => List.mem_cons.mpr (Or.inr old))
      · rw [upsert, if_neg less, if_neg equal] at mem
        cases room
        · exact Or.inr mem
        · exact List.mem_cons.mp mem

theorem upsert_sorted {fresh : Row} {room : Bool} {rows : List Row}
    (sorted : rows.Pairwise KeyBefore) : (upsert fresh room rows).Pairwise KeyBefore := by
  induction sorted with
  | nil => cases room <;> simp [upsert]
  | @cons hd tl before ordered ih =>
    by_cases less : hd.key < fresh.key
    · rw [upsert, if_pos less]
      refine .cons ?_ ih
      intro row member
      rcases upsert_members member with same | old
      · subst row
        exact (key_before _ _).mpr less
      · exact before row old
    · by_cases equal : hd.key = fresh.key
      · rw [upsert, if_neg less, if_pos equal]
        refine .cons ?_ ordered
        intro row member
        apply (key_before _ _).mpr
        rw [← equal]
        exact (key_before _ _).mp (before row member)
      · have freshBefore : KeyBefore fresh hd := by
          rcases key_trichotomy hd.key fresh.key with lt | same | gt
          · exact (less lt).elim
          · exact (equal same).elim
          · exact (key_before _ _).mpr gt
        cases room
        · simpa [upsert,less,equal] using List.Pairwise.cons before ordered
        · rw [upsert, if_neg less, if_neg equal]
          refine .cons ?_ (.cons before ordered)
          intro row member
          rcases List.mem_cons.mp member with same | old
          · simpa only [same] using freshBefore
          · exact key_trans freshBefore (before row old)


def placeAt (rows : List Row) (fresh : Row) (room : Bool) (index : Nat) : List Row :=
  match rows[index]? with
  | some old =>
    if old.key = fresh.key then rows.set index fresh
    else if room then rows.take index ++ fresh :: rows.drop index else rows
  | none => if room then rows.take index ++ fresh :: rows.drop index else rows

theorem placeAt_succ (head fresh : Row) (tail : List Row) (room : Bool) (i : Nat) :
    placeAt (head::tail) fresh room (i+1) = head :: placeAt tail fresh room i := by
  unfold placeAt
  rw [List.getElem?_cons_succ]
  cases tail[i]? with
  | none => cases room <;> simp
  | some old => by_cases same : old.key = fresh.key <;> cases room <;> simp [same]

theorem placeAt_insertionIndex (fresh : Row) (rows : List Row) (room : Bool) :
    placeAt rows fresh room (insertionIndex rows fresh.key) = upsert fresh room rows := by
  induction rows with
  | nil => cases room <;> rfl
  | cons head tail ih =>
    by_cases less : head.key < fresh.key
    · have ordered : EthLib.Networking.Enr.keyLt head.enrPair.1 ⟨fresh.key.toArray⟩ :=
        (key_before _ _).mpr less
      have next : insertionIndex (head::tail) fresh.key = insertionIndex tail fresh.key+1 := by
        unfold insertionIndex
        rw [List.takeWhile_cons,decide_eq_true ordered,if_pos rfl]
        rfl
      rw [next,placeAt_succ,ih,upsert,if_pos less]
    · have ordered : ¬EthLib.Networking.Enr.keyLt head.enrPair.1 ⟨fresh.key.toArray⟩ :=
        fun h => less ((key_before _ _).mp h)
      have next : insertionIndex (head::tail) fresh.key = 0 := by
        unfold insertionIndex
        rw [List.takeWhile_cons,decide_eq_false_iff_not.mpr ordered]
        rfl
      rw [next,upsert,if_neg less]
      unfold placeAt
      rw [List.getElem?_cons_zero]
      by_cases same : head.key = fresh.key <;> cases room <;> simp [same]

theorem update_entries_eq (rows : List Row) (fresh : Row) :
    (Discv5.EntrySet.update rows fresh).2 = upsert fresh (decide (rows.length < capacity)) rows := by
  rw [← placeAt_insertionIndex]
  unfold Discv5.EntrySet.update decideUpdate placeAt
  cases found : rows[insertionIndex rows fresh.key]? with
  | none =>
    by_cases room : rows.length < capacity <;> simp [room,found]
  | some previous =>
    by_cases same : previous.key = fresh.key <;>
      by_cases room : rows.length < capacity <;> simp [same,room,found]

theorem update_valid {rows : List Row} {fresh : Row} (valid : ∀ r ∈ rows, r.Valid) (input : fresh.Valid) :
    ∀ r ∈ (Discv5.EntrySet.update rows fresh).2, r.Valid := by
  intro row mem
  rw [update_entries_eq] at mem
  rcases upsert_members mem with same | old
  · exact same ▸ input
  · exact valid _ old

theorem update_sorted {rows : List Row} {fresh : Row} (order : rows.Pairwise KeyBefore) :
    (Discv5.EntrySet.update rows fresh).2.Pairwise KeyBefore := by
  rw [update_entries_eq]
  exact upsert_sorted order


theorem update_length {rows : List Row} {fresh : Row} (bound : rows.length ≤ capacity) :
    (Discv5.EntrySet.update rows fresh).2.length ≤ capacity := by
  let idx := insertionIndex rows fresh.key
  have insertFits : rows.length < capacity →
      (rows.take idx ++ fresh :: rows.drop idx).length ≤ capacity := by
    intro fit
    simp only [List.length_append,List.length_take,List.length_cons,List.length_drop]
    omega
  unfold Discv5.EntrySet.update decideUpdate
  change (match (match rows[idx]? with
    | some old => if old.key = fresh.key then Outcome.replaced idx
      else if rows.length < capacity then .inserted idx else .full
    | none => if rows.length < capacity then .inserted idx else .full) with
    | .full => (Outcome.full,rows)
    | .replaced i => (Outcome.replaced i,rows.set i fresh)
    | .inserted i => (Outcome.inserted i,rows.take i ++ fresh :: rows.drop i)).2.length ≤ capacity
  cases rows[idx]? with
  | none =>
    by_cases room : rows.length < capacity
    · simpa only [if_pos room] using insertFits room
    · simpa only [if_neg room] using bound
  | some old =>
    by_cases same : old.key = fresh.key
    · simp only [if_pos same,List.length_set]
      exact bound
    · simp only [if_neg same]
      by_cases room : rows.length < capacity
      · simpa only [if_pos room] using insertFits room
      · simpa only [if_neg room] using bound

theorem enrPair_injective : Function.Injective Discv5.EntrySet.Entry.enrPair := by
  intro a b h
  have key := congrArg (fun pair : ByteArray × EthLib.Serialization.Rlp.Item => pair.1.data.toList) h
  have value := congrArg (fun pair : ByteArray × EthLib.Serialization.Rlp.Item =>
    match pair.2 with
    | .bytes data => data.data.toList
    | .list _ => []) h
  simp only [Discv5.EntrySet.Entry.enrPair, List.toList_toArray] at key value
  cases a
  cases b
  congr

end Discv5.SetEndpoint
