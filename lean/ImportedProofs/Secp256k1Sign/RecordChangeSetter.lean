import ImportedProofs.Secp256k1Sign.RecordChangeCommit

namespace Discv5.RecordBuild.Change
open Discv5.Baseline (Address)
open Discv5.EntrySet (Entry)
open Discv5.SetEndpoint (rawUpdate)

set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

/-- Both setters provide the same interface to the journal. A nonzero
    status may still accompany a partial update of the endpoint entries. -/
structure Setter (x : Input) (ws : List Entry) (old fresh : SlotBytes)
    (status : Option Address) (count : Address) : Prop where
  code : status = some (if full x ws then 1 else 0)
  size : count = BitVec.ofNat 64 (next x ws).entries.length
  bytes : ∀ i < 16, ∀ j < 96, fresh i j = (rawUpdate x.entries old ws).bytes i j

variable {x : Input} {ws : List Entry} {old fresh : SlotBytes} {status : Option Address}
    {count : Address} {before current saved after : StateBytes}

theorem Setter.single (code : EntrySet.Outcome → Address)
    (ok : ∀ e, code e = if e = .full then 1 else 0)
    {rows : List Entry} {item : Entry} {n : Nat} {seq : UInt64}
    (length : rows.length = n)
    (returned : status = some (code (EntrySet.update rows item).1))
    (size : count = BitVec.ofNat 64 (EntrySet.update rows item).2.length)
    (bytes : ∀ i < 16, ∀ j < 96,
      fresh i j = EntrySet.outputByte (EntrySet.update rows item).1 item old n i j) :
    Setter ⟨seq,rows⟩ [item] old fresh status count := by
  constructor
  · rw [returned,ok]
    simp only [full,Change.singleton,decide_eq_true_eq]
  · simpa only [next,Change.singleton] using size
  · intro i hi j hj
    rw [bytes i hi j hj]
    simp only [SetEndpoint.rawUpdate,List.foldl_cons,List.foldl_nil,SetEndpoint.rawStep,length]

theorem Setter.table (h : Setter x ws (slots before) (slots current) status count)
    (encoded : ∀ j < 8, current (496+j) = Action.littleByte count j)
    (frame : ∀ i < 2096, i < 496 ∨ 2040 ≤ i → current i = before i) :
    Same current (tableByte before (rawUpdate x.entries (slots before) ws)) := by
  intro i hi
  rw [tableByte]
  split
  · rw [(byte_table (x := x) (writes := ws) (slots before)).2,← h.size,
      ← encoded (i-496) (by omega),show 496+(i-496) = i by omega]
  split
  · rw [← h.bytes _ (by omega) _ (by omega)]
    simp only [slots,show 504 + 96*((i-504)/96) + (i-504)%96 = i by omega]
  exact frame i hi (by omega)

theorem Setter.rejected (h : Setter x ws (slots before) (slots current) status count)
    (encoded : ∀ j < 8, current (496+j) = Action.littleByte count j)
    (frame : ∀ i < 2096, i < 496 ∨ 2040 ≤ i → current i = before i)
    (bad : status ≠ some 0) (snapshot : Snapshot before saved)
    (restored : Restore current saved after) (sk : Vector UInt8 32) :
    full x ws = true ∧ result x ws sk = (x, none) ∧ Same after before := by
  have failed : full x ws = true := by
    cases test : full x ws with
    | true => rfl
    | false => exact (bad (h.code.trans (by rw [test];rfl))).elim
  exact ⟨failed,full_rollback failed,reject_table snapshot (h.table encoded frame) restored⟩

theorem Setter.accepted (h : Setter x ws (slots before) (slots current) status count)
    (encoded : ∀ j < 8, current (496+j) = Action.littleByte count j)
    (frame : ∀ i < 2096, i < 496 ∨ 2040 ≤ i → current i = before i)
    (good : status = some 0)
    (incremented : Same after (writeSeq (x.seq + 1) current)) :
    full x ws = false ∧ Same after (prepared before x ws) := by
  constructor
  · by_contra bad
    have failed := Bool.eq_true_of_not_eq_false bad
    have code := h.code
    rw [good,failed] at code
    contradiction
  · intro i hi
    rw [incremented i hi,prepared]
    simp only [writeSeq,(h.table encoded frame) i hi]
    rfl

end Discv5.RecordBuild.Change
