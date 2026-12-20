import ImportedProofs.Secp256k1Sign.RecordChangeResult

namespace Discv5.RecordBuild.Change

open Discv5.EntrySet (Entry)
open Discv5.SetEndpoint (KeyBefore RawTable rawUpdate)
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open Discv5.Imported.Secp256k1Sign.Supplier (report record_call)
set_option maxRecDepth 25000
set_option maxHeartbeats 2400000
attribute [local irreducible] RecordBuild.reference signRecord build

variable {x : Input} {sk : Vector UInt8 32} {writes : List Entry}

abbrev StateBytes := Nat → BitVec 8
abbrev SlotBytes := Nat → Nat → UInt8

def slots (before : StateBytes) : SlotBytes :=
  fun i j => UInt8.ofBitVec (before (504 + 96*i + j))

def writeSeq (seq : UInt64) (before : StateBytes) : StateBytes :=
  fun j => if 104 ≤ j ∧ j < 112 then Action.littleByte seq.toBitVec (j-104) else before j

def tableByte (before : StateBytes) (table : RawTable) : StateBytes :=
  fun j =>
    if 496 ≤ j ∧ j < 504 then Action.littleByte (BitVec.ofNat 64 table.entries.length) (j-496)
    else if 504 ≤ j ∧ j < 2040 then (table.bytes ((j-504)/96) ((j-504)%96)).toBitVec
    else before j

def prepared (before : StateBytes) (x : Input) (ws : List Entry) :=
  writeSeq (next x ws).seq (tableByte before (rawUpdate x.entries (slots before) ws))

def state (before : StateBytes) (x : Input) (ws : List Entry) (sk : Vector UInt8 32) : StateBytes :=
  match wire x ws sk with
  | none => before
  | some bs => stateByte (prepared before x ws) (some bs)

def Snapshot (before saved : StateBytes) :=
  ∀ i < 1544, saved i = before (496+i)

def Same (a b : StateBytes) := ∀ i < 2096, a i = b i

def Restore (current saved after : StateBytes) :=
  ∀ i < 2096, after i = if 496 ≤ i ∧ i < 2040 then saved (i-496) else current i

def Sequence (before : StateBytes) (seq : UInt64) :=
  ∀ j < 8, before (104+j) = Action.littleByte seq.toBitVec j

theorem Snapshot.restore {before saved current after : StateBytes}
    (backup : Snapshot before saved) (copy : Restore current saved after)
    (unchanged : ∀ i < 2096, i < 496 ∨ 2040 ≤ i → current i = before i) :
    Same after before := by
  intro i hi
  rw [copy i hi]
  split
  · rw [backup (i-496) (by omega),show 496+(i-496) = i by omega]
  · exact unchanged _ hi (by omega)

theorem reject_table {before saved current after : StateBytes} {table : RawTable}
    (backup : Snapshot before saved) (written : Same current (tableByte before table))
    (copy : Restore current saved after) : Same after before := by
  apply backup.restore copy
  intro i hi off
  rw [written i hi]
  simp only [tableByte,if_neg (show ¬(496 ≤ i ∧ i < 504) by omega),
    if_neg (show ¬(504 ≤ i ∧ i < 2040) by omega)]

theorem reject_signature {before saved stage attempted prior after : StateBytes}
    (seq : Sequence before x.seq) (backup : Snapshot before saved)
    (staged : Same stage (prepared before x writes)) (failed : Same attempted stage)
    (decrement : Same prior (writeSeq x.seq attempted)) (copy : Restore prior saved after) :
    Same after before := by
  apply backup.restore copy
  intro i hi off
  rw [decrement i hi,writeSeq]
  split
  · rw [← seq (i-104) (by omega),show 104+(i-104) = i by omega]
  · rename_i outside
    rw [failed _ hi,staged _ hi,prepared,writeSeq,if_neg outside]
    simp only [tableByte,if_neg (show ¬(496 ≤ i ∧ i < 504) by omega),
      if_neg (show ¬(504 ≤ i ∧ i < 2040) by omega)]

theorem publication {before stage after : StateBytes} {bs : ByteArray}
    (done : wire x writes sk = some bs) (staged : Same stage (prepared before x writes))
    (built : Same after (stateByte stage (some bs))) :
    Same after (state before x writes sk) := by
  intro i hi
  rw [state,done,built i hi]
  simp only [stateByte,staged i hi]

theorem failure {before : StateBytes} (noRecord : wire x writes sk = none) :
    state before x writes sk = before := by rw [state,noRecord]

end Discv5.RecordBuild.Change
