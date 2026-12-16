import Proofs.Discv5NodesRecordInitial

namespace Discv5.NodesRecord
open Discv5.Baseline
open Discv5.OnAddNode (Reader)
open Discv5.Reference.CandidateFind (slotAddress)

/-- Only the target and counted identifiers control lookup and insertion.
    Do not compare candidate payloads, flags, unused slots or the found counter. -/
def rowKeys (row : Lookup) :=
  (row.target, row.active.map fun current => current.peer.id)

def RowPublic (l : Layout) (m n : Reader) : Prop :=
  rowKeys (lookupAt m l.lookup) = rowKeys (lookupAt n l.lookup)

variable {l : Layout} {m n a b : Reader} {idx : Nat} {r : ENRDecode.CheckedRecord}
    {q : Request}

theorem RowPublic.before (same : RowPublic l m n) (v : l.Valid)
    (slot : l.lookupIndex = some idx) (left : Initial l m q) (right : Initial l n q)
    (fa : Unchanged l a m) (fb : Unchanged l b n) : RowPublic l a b := by
  unfold RowPublic
  rw [fa.lookup v left slot,fb.lookup v right slot]
  exact same

theorem RowPublic.transfer (same : RowPublic l m n)
    (left : lookupAt a l.lookup = lookupAt m l.lookup)
    (right : lookupAt b l.lookup = lookupAt n l.lookup) : RowPublic l a b := by
  unfold RowPublic
  rw [left,right]
  exact same

theorem RowPublic.target (h : RowPublic l m n) : m.node l.lookup = n.node l.lookup :=
  congrArg Prod.fst h

theorem RowPublic.ids (h : RowPublic l m n) :
    (peers m l.lookup).map (fun c => c.peer.id) = (peers n l.lookup).map (fun c => c.peer.id) :=
  congrArg Prod.snd h

theorem RowPublic.count (h : RowPublic l m n) :
    peerCount m l.lookup = peerCount n l.lookup := by
  simpa only [List.length_map,peers_length] using congrArg List.length h.ids

theorem RowPublic.slot (h : RowPublic l m n) (i : Nat) (hi : i < peerCount m l.lookup) :
    m.node (slotAddress l.lookup i) = n.node (slotAddress l.lookup i) := by
  have ha : i < (peers m l.lookup).length := by rwa [peers_length]
  have hb : i < (peers n l.lookup).length := by rwa [peers_length,← h.count]
  have observed := congrArg (fun xs => xs[i]?) h.ids
  simp only [List.getElem?_map,List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb,
    Option.map_some,Option.some.injEq] at observed
  simp only [peers,List.getElem_map,List.getElem_range] at observed
  exact observed

theorem RowPublic.slot_byte (h : RowPublic l m n) (i : Nat) (hi : i < peerCount m l.lookup)
    (k : Nat) (hk : k < 32) : peerKeys m l.lookup i k = peerKeys n l.lookup i k := by
  exact (m.network _ _ hk).symm.trans
    ((congrArg (fun id => NodeAdd.idBytes id k) (h.slot i hi)).trans (n.network _ _ hk))

theorem StagedPeer.node (h : StagedPeer l m r) : m.node l.view.base = decodedId r :=
  id_ext fun i hi => (m.network _ _ hi).trans (h.id i hi)

theorem RowPublic.seen (h : RowPublic l m n) (left : StagedPeer l m r)
    (right : StagedPeer l n r) : seenAt l m = seenAt l n := by
  have keys := congrArg (fun ids => ids.any (fun id => id == decodedId r)) h.ids
  simpa only [seenAt,CandidateInsert.alreadyKnown,peerAt,left.node,right.node,
    List.any_map,Function.comp_def] using keys

end Discv5.NodesRecord
