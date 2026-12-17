import ImportedProofs.Discv5OnNodes.Peer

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
open NodesRecord (peerSlot peers peerCount lookupAt)
open LookupAdvance (lookupArea candidateArea Peers Peer Remaining)
open Reference.CandidateFind (slotAddress)

variable {l : Layout} {m : Memory} {r : Reader} {a : Word} {k : Fin 4}
  {d : SendMessage.Input} {b : Fin 32} {j : Fin 16} {i : Input}

def freeSlots (m : Memory) (l : Layout) (b : Fin 32) :=
  (List.finRange 32).filter (fun t => t == b || marker m l t.val == 0)

theorem free_sorted (m : Memory) (l : Layout) (b : Fin 32) :
    (freeSlots m l b).Pairwise (fun u w => u.val < w.val) := by
  apply List.Pairwise.filter
  decide +kernel

theorem free_mem (m : Memory) (l : Layout) (b t : Fin 32) :
    t ∈ freeSlots m l b ↔ t = b ∨ marker m l t.val = 0 := by simp [freeSlots]

def liveRow (r : Reader) (m : Memory) (l : Layout) (k : Fin 4) (d : SendMessage.Input)
    (b : Fin 32) : LookupAdvance.Input :=
  let q := (lookupArea l k).base
  ⟨r.word (q+32),k,r.node q,r.word (q+40),peers r q,freeSlots m l b,d.capacity,d.used⟩

theorem Views.live_header (v : Views r m)
    (l : Layout) (k : Fin 4) (d : SendMessage.Input) (b : Fin 32) :
    LookupAdvance.Header l (liveRow r m l k d b) m := by
  refine ⟨v.id_at _,(v.word _).symm,?_,(v.word _).symm⟩
  simp only [liveRow,NodesRecord.peers_length,peerCount,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  exact (v.word _).symm

theorem peer_at {c : CandidateInsert.Candidate} (hit : (peers r a)[j.val]? = some c) :
    c = peerSlot r a j.val := by
  rw [List.getElem?_eq_getElem (List.getElem?_eq_some_iff.mp hit).choose] at hit
  simp only [peers,List.getElem_map,List.getElem_range,Option.some.injEq] at hit
  exact hit.symm

theorem Views.live_peers (v : Views r m)
    (d : SendMessage.Input) (b : Fin 32) (good : UsableRow (lookupAt r (lookupArea l k).base)) :
    ∃ book : Peers, Remaining l (liveRow r m l k d b) book 0 m := by
  let q := (lookupArea l k).base
  have one (j : Fin 16) : ∃ dest, ∀ c, (peers r q)[j.val]? = some c → Peer l k j c dest m := by
    cases found : (peers r q)[j.val]? with
    | none => exact ⟨d,fun _ bad => by contradiction⟩
    | some c =>
      have usable := good c (List.mem_of_getElem? found)
      have localEq := peer_at found
      rw [localEq] at usable
      obtain ⟨dest,ok⟩ := v.recipient d usable
      refine ⟨dest,?_⟩
      intro z eq
      cases eq
      rw [localEq]
      exact ok
  refine ⟨fun j => Classical.choose (one j),v.live_header l k d b,
    fun j => Classical.choose_spec (one j),?_⟩
  intro j c _ hit
  change (peers r q)[j.val]? = some c at hit
  rw [peer_at hit]
  change m.read64 ((candidateArea l k j).base+104) = r.word (slotAddress (lookupArea l k).base j.val+104)
  rw [slot_base,v.word]

end Discv5.OnNodes
