import ImportedProofs.Discv5OnNodes.Sources

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000


open NodesRecord (Descriptor ListView Request Initial)
open OnAddNode (Reader)
open Arm64 (Memory)

variable {a : NodesRecord.Layout} {l : Layout} {i : Input}
  {r : Reader} {m : Memory} {q : Request} {j : Nat} {x : Item}

theorem request_unique (h : Initial (visitLayout l i j x) r q) (v : Views r m) :
    q = sought r m l i := by
  have ds : q.distances = distances m (record l (indexOf i)).base := by
    have count := h.request.count
    rw [v.byte,request_addr] at count
    apply List.ext_getElem
    · simp only [distances,List.length_ofFn,count]
    intro k hk _
    have val := h.request.distances.values k hk
    rw [v.byte] at val
    rw [← val]
    simp only [distances,List.getElem_ofFn,NodesRecord.distancePtr,request_addr,Nat.zero_add]
  have id := h.responder
  rw [request_addr] at id
  cases q
  simp only [sought,ds.symm,id]

theorem length_unique (d e : Descriptor a) : d.length = e.length := by
  have items := d.descriptor.symm.trans e.descriptor
  have hit := Item.list.inj items
  have eq := Except.ok.inj (d.view.joined.symm.trans
    ((congrArg EthLib.Serialization.Rlp.joinEncodings hit).trans e.view.joined))
  apply BitVec.eq_of_toNat_eq
  rw [← d.view.length,← e.view.length,eq]

theorem view_unique {items : List Item} {size : Word} (d e : ListView items size) : d = e := by
  have header := Except.ok.inj (d.headerEq.symm.trans e.headerEq)
  have bytes := Except.ok.inj (d.joined.symm.trans e.joined)
  cases d
  cases e
  simp only at header bytes
  cases header
  cases bytes
  rfl

theorem descriptor_unique (v : a.Valid) (d e : Descriptor a)
    (offset : BitVec.ofNat 64 d.payload = BitVec.ofNat 64 e.payload) : d = e := by
  have items := Item.list.inj (d.descriptor.symm.trans e.descriptor)
  have len := length_unique d e
  have size : d.payload = e.payload := by
    have hd := d.located.bounds v
    have he := e.located.bounds v
    have eq := congrArg BitVec.toNat offset
    rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at eq
    exact eq
  cases d with
  | mk xs _ n b u _ =>
    cases e with
    | mk ys _ k c w _ =>
      simp only at items len size
      subst ys k c
      cases view_unique u w
      rfl

end Discv5.OnNodes
