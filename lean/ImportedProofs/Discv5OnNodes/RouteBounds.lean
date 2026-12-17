import ImportedProofs.Discv5OnNodes.Updates

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000


open Reference.NodeCount (slots slotAddress)
open NodeAdd (Table CheckedRecord Decision)
open Discv5.Baseline
open OnAddNode (window window_base)

def InTable : Decision → Prop
  | .install j .. | .refresh j _ => j < slots
  | _ => True

theorem free_bounded (a : Table) (bucket : Word) (ep : ENREndpoint.Endpoint) :
    InTable (NodeAdd.selectFree a bucket ep) := by
  unfold NodeAdd.selectFree
  dsimp only
  split
  · split
    · trivial
    · rename_i k hit
      exact (NodeAdd.free_index hit).1
  · split
    · trivial
    · rename_i k hit
      split at hit
      · exact (NodeAdd.free_index hit).1
      · exact (NodeAdd.oldest_index hit).1

theorem route_bounded (a : Table) (r : CheckedRecord) :
    InTable (NodeAdd.reference a r) := by
  unfold NodeAdd.reference
  split
  · trivial
  · split
    · trivial
    · split
      · rename_i k hit
        dsimp only
        split
        · exact NodeAdd.find_in_range (record := r) hit
        · trivial
      · dsimp only
        split
        · exact free_bounded _ _ _
        · trivial

theorem decision_bounded (i : NodesRecord.Input) (x : Item) : InTable (decision i x) := by
  unfold decision NodesRecord.reference
  split
  · trivial
  · split
    · trivial
    · unfold NodesRecord.checked
      split
      · dsimp only
        split
        · rw [accepted_decision]
          exact route_bounded _ _
        · trivial
      · trivial

def nativeSlot (l : NodesRecord.Layout) (j : Nat) : Region :=
  ⟨slotAddress (l.state+2096#64) j,448⟩

def timer (l : NodesRecord.Layout) := window l.state 168 8

variable {l : NodesRecord.Layout} {j k : Nat} {a : Address}

theorem slot_base_nat (v : l.Valid) (fit : j < slots) :
    (nativeSlot l j).base.toNat = l.state.toNat + (2096 + 448*j) := by
  have small : j < 442 := fit
  change (l.state + 2096#64 + BitVec.ofNat 64 (448*j)).toNat = _
  rw [show 2096#64 = BitVec.ofNat 64 2096 from rfl,BitVec.add_assoc,← BitVec.ofNat_add]
  exact window_base v.stateValid (show 2096+448*j < l.stateRegion.size by change _ < 245392;omega)

theorem native_slot_valid (v : l.Valid) (fit : j < slots) : (nativeSlot l j).Valid := by
  have small : j < 442 := fit
  have limit : l.state.toNat+245392 ≤ 2^64 := v.stateValid
  change (nativeSlot l j).base.toNat + 448 ≤ 2^64
  rw [slot_base_nat v fit]
  omega

theorem slot_in_table (v : l.Valid) (fit : j < slots) (hit : (nativeSlot l j).Contains a) :
    l.table.Contains a := by
  have small : j < 442 := fit
  have loc : l.table.base.toNat = l.state.toNat + 2096 :=
    window_base v.stateValid (show 2096 < l.stateRegion.size by change 2096 < 245392;decide)
  rw [Region.Contains,slot_base_nat v fit] at hit
  rw [Region.Contains,loc]
  have width : (nativeSlot l j).size = 448 := rfl
  have total : l.table.size = 198016 := rfl
  omega

theorem slot_disjoint (v : l.Valid) (fit : j < slots) (bound : k < slots) (ne : j ≠ k)
    (hit : (nativeSlot l j).Contains a) : ¬ (nativeSlot l k).Contains a := by
  intro also
  rw [Region.Contains,slot_base_nat v fit] at hit
  rw [Region.Contains,slot_base_nat v bound] at also
  have widths (n : Nat) : (nativeSlot l n).size = 448 := rfl
  rw [widths] at hit also
  omega

theorem timer_apart (v : l.Valid) (hit : l.table.Contains a) : ¬ (timer l).Contains a := by
  intro inside
  have origin : l.table.base.toNat = l.state.toNat + 2096 :=
    window_base v.stateValid (show 2096 < l.stateRegion.size by change 2096 < 245392;decide)
  have loc : (timer l).base.toNat = l.state.toNat + 168 :=
    window_base v.stateValid (show 168 < l.stateRegion.size by change 168 < 245392;decide)
  rw [Region.Contains,origin] at hit
  rw [Region.Contains,loc] at inside
  have size : (timer l).size = 8 := rfl
  omega

end Discv5.OnNodes
