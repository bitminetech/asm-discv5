import ImportedProofs.Discv5OnNodes.AnswerKeys
import ImportedProofs.Discv5OnNodes.Markers

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000


open Arm64 (Memory)
open OnAddNode (Reader)
open LookupAdvance (lookupArea scanKey)
open NodesRecord (peers)
variable {l : Layout} {i : Input} {d d' : SendMessage.Input} {m n t w : Memory}
  {code : Word → Prop} {r s : Reader}

theorem Counted.id (h : Counted l i d code m r n) (k : Nat) :
    (closing l i d r n).id k =
      if k < 32 then (i.requests (indexOf i)).nodeId k else 0 := by
  rw [closing,closing_index h.1.choose_spec.1.selected]
  change (if k < 32 then n.read8 (requestPtr l i + num k) else 0) = _
  split
  · rename_i fit
    exact h.markers.node k fit
  · rfl

theorem Counted.active (h : Counted l i d code m r n) (lookup : (chosen i).purpose = 1) :
    (closing l i d r n).lookup.active = i.active (chosen i).index.toNat := by
  have prior := h.1.choose_spec.1
  change r.word ((lookupArea l (rowIndex i)).base+32) = _
  rw [prior.views.word,prior.ending.flag lookup]

def control (l : Layout) (i : Input) (r : Reader) :=
  let p := (lookupArea l (rowIndex i)).base
  (r.node p,(peers r p).map scanKey)

/-- Only an active lookup needs candidate keys. A check instead uses
    the occupied-slot mask and the first matching routing slot. -/
structure EndState (l : Layout) (i : Input) (d d' : SendMessage.Input)
    (r s : Reader) (n w : Memory) : Prop where
  row : (chosen i).purpose = 1 → i.active (chosen i).index.toNat ≠ 0 →
    control l i r = control l i s
  peer : (chosen i).purpose = 2 →
    RequestEnd.peer (closing l i d r n) = RequestEnd.peer (closing l i d' s w)
  occupied : (chosen i).purpose = 2 → ∀ j < NodeFind.slotCount,
    (((closing l i d r n).peers j).marker != 0#8) = (((closing l i d' s w).peers j).marker != 0#8)

theorem EndState.keys (data : EndState l i d d' r s n w)
    (left : Counted l i d code m r n) (right : Counted l i d' code t s w) :
    RequestEnd.AnswerKeys (closing l i d r n) (closing l i d' s w) := by
  have flag (lookup : (chosen i).purpose = 1) :=
    (left.active lookup).trans (right.active lookup).symm
  refine ⟨rfl,rfl,rfl,rfl,funext fun k => (left.id k).trans (right.id k).symm,
    rfl,rfl,rfl,flag,?_,data.peer,data.occupied⟩
  intro lookup live
  rw [left.active lookup] at live
  have eq := data.row lookup live
  exact ⟨rfl,flag lookup,congrArg Prod.fst eq,congrArg Prod.snd eq,
    left.markers.free right.markers (closingSlot i)⟩

end Discv5.OnNodes
