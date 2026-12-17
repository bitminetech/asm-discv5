import Reference.Discv5NodesRecord
import ImportedProofs.Discv5OnNodes.PrefixItems

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000


open Arm64 (Memory)
open NodesRecord (recordWire)

/-- Only a short list reaches the copy call. The header is written before
    the wire bytes, so the suffix of an earlier record can remain visible. -/
def stageMap (base : Word) (m : Memory) (x : Item) : Memory :=
  match recordWire x with
  | none => m
  | some wire =>
    if wire.size ≤ 300 then
      let a := m.write64 (base + 16#64) (BitVec.ofNat 64 wire.size)
      let b := a.write64 (base + 0#64) 328#64
      let c := b.write64 (base + 8#64) 24#64
      c.writeBytes (base + 24#64) (wire.data.toList.map UInt8.toBitVec)
    else m

theorem write_blocks {m n : Memory} {p : Word} (addr : Word) (xs : List (BitVec 8))
    (same : m.read8 p = n.read8 p) :
    (m.writeBytes addr xs).read8 p = (n.writeBytes addr xs).read8 p := by
  induction xs generalizing m n addr with
  | nil => exact same
  | cons x xs ih =>
    apply ih
    by_cases eq : p = addr
    · simp only [Memory.read8,Memory.write8,if_pos eq]
    · simpa only [Memory.read8,Memory.write8,if_neg eq] using same

theorem write_size {m n : Memory} {p : Word} (addr val : Word)
    (same : m.read8 p = n.read8 p) :
    (m.write64 addr val).read8 p = (n.write64 addr val).read8 p := by
  have one {m n : Memory} (q : Word) (b : BitVec 8) (h : m.read8 p = n.read8 p) :
      (m.write8 q b).read8 p = (n.write8 q b).read8 p := by
    by_cases eq : p = q
    · simp only [Memory.read8,Memory.write8,if_pos eq]
    · simpa only [Memory.read8,Memory.write8,if_neg eq] using h
  unfold Memory.write64
  repeat apply one
  exact same

theorem stage_point {m n : Memory} {p : Word} (base : Word) (x : Item)
    (same : m.read8 p = n.read8 p) :
    (stageMap base m x).read8 p = (stageMap base n x).read8 p := by
  unfold stageMap
  split
  · exact same
  split
  · exact write_blocks _ _ (write_size _ _ (write_size _ _ (write_size _ _ same)))
  exact same

theorem stage_many {m n : Memory} {p : Word} (base : Word) (xs : List Item)
    (same : m.read8 p = n.read8 p) :
    (xs.foldl (stageMap base) m).read8 p = (xs.foldl (stageMap base) n).read8 p := by
  induction xs generalizing m n with
  | nil => exact same
  | cons x xs ih => exact ih (stage_point base x same)

end Discv5.OnNodes
