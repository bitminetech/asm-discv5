import ImportedProofs.Secp256k1Sign.RecordChangeRows

namespace Discv5.RecordBuild.Change

open Discv5.Baseline (Address)
open Arm64 (Memory)

set_option maxHeartbeats 2200000
set_option maxRecDepth 28000

/-- Both native setters return a count and an entry list. The byte-level
    condition accounts for unused bytes in each of the sixteen slots. -/
structure Update (x : Input) (ws : List EntrySet.Entry) (source current : ReadByte)
    (base : Address) (status : Option Address) : Prop where
  effect : Staged x ws (window source base) (window current base) status
  active : Rows current base (next x ws).entries

variable {x : Input} {ws : List EntrySet.Entry} {base : Address} {source current : ReadByte}
    {before saved prior : StateBytes} {sk : Vector UInt8 32} {status : Option Address}
    {m : Memory} {req : Request}

theorem Same.slots_eq (same : Same (window source base) before) (i : Nat) (hi : i < 16)
    (j : Nat) (hj : j < 96) : slots (window source base) i j = slots before i j :=
  congrArg UInt8.ofBitVec (same _ (by omega))

theorem Update.sequence (h : Update x ws source current base status)
    (seq : Sequence (window source base) x.seq) :
    Sequence (window current base) x.seq := by
  obtain ⟨_,_,_,frame⟩ := h.effect
  exact seq.kept frame

theorem Update.stage (h : Update x req.writes source current base status)
    (ok : status = some 0) (ordered : Ordered x) (valid : req.Valid)
    (secret : field source base 32 = sk.toList)
    (inc : Same (stateAt m base) (writeSeq (x.seq+1) (window current base))) :
    full x req.writes = false ∧
    Same (stateAt m base) (prepared (window source base) x req.writes) ∧
    StateInput m base (next x req.writes) sk := by
  obtain ⟨room,ready⟩ := h.effect.incremented ok inc
  exact ⟨room,ready,h.effect.to_input ordered (Request.valid_writes valid) secret h.active inc⟩

theorem Update.declined (h : Update x req.writes source current base status)
    (bad : status ≠ some 0) (backup : Snapshot (window source base) saved) :
    Rejection x req sk (window source base) saved (window current base) :=
  h.effect.rejected bad backup

theorem Same.sequence (same : Same prior before) (h : Sequence before x.seq) :
    Sequence prior x.seq := h.kept (fun i hi _ => same i hi)

theorem Same.snapshot (same : Same prior before) (backup : Snapshot before saved) :
    Snapshot prior saved := fun i hi => (backup i hi).trans (same _ (by omega)).symm

theorem Same.secret (same : Same (window source base) (window current base))
    (key : field current base 32 = sk.toList) : field source base 32 = sk.toList := by
  rw [← key]
  unfold field
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.mp hi
  exact congrArg UInt8.ofBitVec (same i (by omega))

open Discv5.SetEndpoint (rawUpdate rawStep RawTable)

def TablesAgree (a b : RawTable) :=
  a.entries = b.entries ∧ ∀ i < 16, ∀ j < 96, a.bytes i j = b.bytes i j

theorem TablesAgree.step {a b : RawTable} (same : TablesAgree a b) (e : EntrySet.Entry) :
    TablesAgree (rawStep a e) (rawStep b e) := by
  unfold TablesAgree rawStep
  rw [same.1]
  refine ⟨rfl,fun i hi j hj => ?_⟩
  generalize EntrySet.update b.entries e = result
  obtain ⟨outcome,entries⟩ := result
  cases outcome with
  | full => exact same.2 _ hi _ hj
  | replaced k =>
    simp only [EntrySet.outputByte]
    split
    · subst k
      simp only [EntrySet.overwriteByte,same.2 _ hi _ hj]
    · exact same.2 _ hi _ hj
  | inserted k =>
    simp only [EntrySet.outputByte]
    split
    · subst k
      simp only [EntrySet.overwriteByte,same.2 _ hi _ hj]
    · split
      · exact same.2 _ (by omega) _ hj
      · exact same.2 _ hi _ hj

theorem TablesAgree.fold {a b : RawTable} (same : TablesAgree a b) (writes : List EntrySet.Entry) :
    TablesAgree (writes.foldl rawStep a) (writes.foldl rawStep b) := by
  induction writes generalizing a b with
  | nil => exact same
  | cons e es ih => exact ih (same.step e)

theorem Same.prepared_eq (same : Same (window source base) before) (x : Input)
    (writes : List EntrySet.Entry) :
    Same (prepared (window source base) x writes) (prepared before x writes) := by
  have tables : TablesAgree (rawUpdate x.entries (slots (window source base)) writes)
      (rawUpdate x.entries (slots before) writes) :=
    TablesAgree.fold (a := ⟨false,x.entries,slots (window source base)⟩)
      (b := ⟨false,x.entries,slots before⟩) ⟨rfl,same.slots_eq⟩ writes
  intro j hj
  simp only [prepared,writeSeq,tableByte,same j hj,tables.1]
  by_cases inside : 504 ≤ j ∧ j < 2040
  · rw [tables.2 ((j-504)/96) (by omega) ((j-504)%96) (by omega)]
  · simp only [if_neg inside]

theorem Same.trans (h : Same prior before) (g : Same before saved) : Same prior saved :=
  fun i hi => (h i hi).trans (g i hi)

theorem Update.ready (h : Update x req.writes source current base status)
    (ok : status = some 0) (ordered : Ordered x) (valid : req.Valid)
    (preserved : Same (window source base) before)
    (secret : field source base 32 = sk.toList)
    (inc : Same (stateAt m base) (writeSeq (x.seq+1) (window current base))) :
    full x req.writes = false ∧ Same (stateAt m base) (prepared before x req.writes) ∧
      StateInput m base (next x req.writes) sk := by
  obtain ⟨room,staged,data⟩ := h.stage ok ordered valid secret inc
  exact ⟨room,staged.trans (preserved.prepared_eq x req.writes),data⟩

end Discv5.RecordBuild.Change
