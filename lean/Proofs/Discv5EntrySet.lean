import Reference.Discv5EntrySet

namespace Discv5.EntrySet

/-- Unsigned byte scan used by the instruction loop. End-of-key checks come
before either byte access, which implements prefix ordering. -/
def keyScan : List UInt8 → List UInt8 → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    if a < b then .lt else if b < a then .gt else keyScan as bs

theorem keyScan_lt (a b : List UInt8) : keyScan a b = .lt ↔ a < b := by
  induction a generalizing b with
  | nil => cases b <;> simp [keyScan]
  | cons x xs ih =>
    cases b with
    | nil => simp [keyScan]
    | cons y ys =>
      rw [keyScan, List.cons_lt_cons_iff]
      by_cases less : x < y
      · simp [less]
      by_cases more : y < x
      · have different : x ≠ y := by
          intro equal
          subst y
          exact (UInt8.lt_irrefl _ more)
        simp [less, more, different]
      have equal : x = y := by
        apply UInt8.toNat_inj.mp
        rw [UInt8.lt_iff_toNat_lt] at less more
        omega
      subst y
      simp [ih]

theorem keyScan_eq (a b : List UInt8) : keyScan a b = .eq ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [keyScan]
  | cons x xs ih =>
    cases b with
    | nil => simp [keyScan]
    | cons y ys =>
      rw [keyScan]
      by_cases less : x < y
      · have different : x ≠ y := by
          intro equal
          subst y
          exact UInt8.lt_irrefl _ less
        simp [less, different]
      by_cases more : y < x
      · have different : x ≠ y := by
          intro equal
          subst y
          exact UInt8.lt_irrefl _ more
        simp [less, more, different]
      have equal : x = y := by
        apply UInt8.toNat_inj.mp
        rw [UInt8.lt_iff_toNat_lt] at less more
        omega
      subst y
      simp [ih]

def scan (key : List UInt8) : List Entry → Nat × Bool
  | [] => (0, false)
  | entry :: rest =>
    match keyScan entry.key key with
    | .lt => let (i, same) := scan key rest; (i + 1, same)
    | .eq => (0, true)
    | .gt => (0, false)

theorem scan_index (key : List UInt8) (entries : List Entry) :
    (scan key entries).1 = insertionIndex entries key := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    cases result : keyScan entry.key key with
    | lt =>
      have below := (keyScan_lt _ _).mp result
      simpa [scan, result, insertionIndex, List.takeWhile, Entry.enrPair, EthLib.Networking.Enr.keyLt, below] using ih
    | eq =>
      have same := (keyScan_eq _ _).mp result
      have notBelow : ¬ entry.key < key := fun less => List.lt_irrefl _ (same ▸ less)
      simp [scan, result, insertionIndex, List.takeWhile, Entry.enrPair, EthLib.Networking.Enr.keyLt, notBelow]
    | gt =>
      have notBelow : ¬ entry.key < key := by
        intro below
        have := (keyScan_lt _ _).mpr below
        rw [result] at this
        contradiction
      simp [scan, result, insertionIndex, List.takeWhile, Entry.enrPair, EthLib.Networking.Enr.keyLt, notBelow]

theorem scan_same (key : List UInt8) (entries : List Entry) :
    (scan key entries).2 = true ↔ (entries[(scan key entries).1]?).map Entry.key = some key := by
  induction entries with
  | nil => simp [scan]
  | cons entry rest ih =>
    cases result : keyScan entry.key key with
    | lt =>
      simpa [scan, result] using ih
    | eq =>
      simp only [scan, result, List.getElem?_cons_zero, Option.map_some, Option.some.injEq]
      exact ⟨fun _ => (keyScan_eq _ _).mp result, fun _ => True.intro⟩
    | gt =>
      have notSame : entry.key ≠ key := by
        intro same
        have := (keyScan_eq _ _).mpr same
        rw [result] at this
        contradiction
      simp [scan, result, notSame]

theorem insertionIndex_bound (entries : List Entry) (key : List UInt8) :
    insertionIndex entries key ≤ entries.length := by
  induction entries with
  | nil => simp [insertionIndex]
  | cons entry rest ih =>
    unfold insertionIndex at *
    by_cases below : entry.key < key
    · simpa [List.takeWhile, Entry.enrPair, EthLib.Networking.Enr.keyLt, below] using Nat.succ_le_succ ih
    · simp [List.takeWhile, Entry.enrPair, EthLib.Networking.Enr.keyLt, below]

theorem full_unchanged {entries : List Entry} {entry : Entry}
    (full : decideUpdate entries entry.key = .full) : update entries entry = (.full, entries) := by
  simp [update, full]

theorem replacement_at_capacity {entries : List Entry} {entry old : Entry}
    (found : entries[insertionIndex entries entry.key]? = some old) (same : old.key = entry.key) :
    update entries entry = (.replaced (insertionIndex entries entry.key),
      entries.set (insertionIndex entries entry.key) entry) := by
  simp [update, decideUpdate, found, same]

end Discv5.EntrySet
