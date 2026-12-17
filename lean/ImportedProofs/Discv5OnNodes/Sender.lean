import ImportedProofs.Discv5OnNodes.Markers
import ImportedProofs.Discv5OnNodes.Key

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
variable {l : Layout} {i : Input} {d d' : SendMessage.Input} {m n t w : Memory}
  {code : Word → Prop} {r s a b : Reader}

variable {j : Nat}

theorem Scanned.sender (h : Scanned l i d code m r n j)
    (v : Views a m) (k : Nat) (fit : k < 32) :
    NodeAdd.idBytes (a.node (requestPtr l i)) k =
      (i.requests (indexOf i)).nodeId k := by
  have source := h.choose_spec.2.2
  rw [a.network _ k fit,v.byte]
  exact (source.source.slot.octet k (by change k < 152;omega)).symm.trans (h.markers.node k fit)

theorem Scanned.same_request (left : Scanned l i d code m r n j)
    (right : Scanned l i d' code t s w j) (v : Views a m) (v' : Views b t)
    (dist : distances m (requestPtr l i) = distances t (requestPtr l i)) :
    sought a m l i = sought b t l i := by
  have id : a.node (requestPtr l i) = b.node (requestPtr l i) := by
    apply NodesRecord.id_ext
    intro k fit
    exact (left.sender v k fit).trans (right.sender v' k fit).symm
  unfold requestPtr at id dist
  rw [sought,sought,id,dist]

end Discv5.OnNodes
