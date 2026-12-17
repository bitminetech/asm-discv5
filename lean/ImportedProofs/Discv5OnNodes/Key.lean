import ImportedProofs.Discv5OnNodes.Canonical
import ImportedProofs.Discv5OnNodes.Origin

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000


open OnAddNode (Reader)
open Arm64 (Memory)
open NodesRecord (id_ext RequestAt)
variable {l : Layout} {i : Input} {r s : Reader} {m n : Memory} {j : Nat} {x : Item}

theorem Origin.sought_eq (h : Origin l i m n) (v : (visitLayout l i j x).Valid)
    (init : Views r m) (after : Views s n) (src : Sources l i m) (dst : Sources l i n) :
    sought s n l i = sought r m l i := by
  have packed := src.packed init j x
  rw [init.byte] at packed
  have orig := request_kept v packed h.slot
  have curr := dst.packed after j x
  rw [after.byte] at curr
  have ds : (sought s n l i).distances = (sought r m l i).distances := by
    apply List.ext_getElem
    · exact curr.count.symm.trans orig.count
    intro k h₁ h₂
    exact (curr.distances.values k h₁).symm.trans (orig.distances.values k h₂)
  have id : s.node (record l (indexOf i)).base = r.node (record l (indexOf i)).base := by
    apply id_ext
    intro k fit
    rw [s.network _ k fit,r.network _ k fit,init.byte,after.byte]
    exact h.slot.octet k (by change k < 152; omega)
  change distances n (record l (indexOf i)).base = distances m (record l (indexOf i)).base at ds
  rw [sought,sought,id,ds]

end Discv5.OnNodes
