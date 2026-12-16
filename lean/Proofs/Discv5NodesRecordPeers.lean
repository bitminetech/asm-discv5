import Proofs.Discv5NodesRecordView

namespace Discv5.NodesRecord
open Discv5.Baseline
open Discv5.OnAddNode (Reader)
open Discv5.Reference.CandidateFind (slotAddress result)
open Discv5.CandidateInsert (Candidate alreadyKnown)

private theorem pack_octet (byte : Nat → BitVec 8) (start count index : Nat) (fits : index < count) :
    (Discv5.Reference.Closer.pack byte start count).extractLsb' (8 * (count - 1 - index)) 8 =
      byte (start + index) := by
  induction count generalizing start index with
  | zero => omega
  | succ count ih =>
    rw [Discv5.Reference.Closer.pack, BitVec.extractLsb'_cast]
    cases index with
    | zero =>
      change ((byte start) ++ Discv5.Reference.Closer.pack byte (start + 1) count).extractLsb'
        (8 * count) 8 = byte start
      rw [BitVec.extractLsb'_append_eq_of_le (Nat.le_refl (8 * count)), Nat.sub_self]
      exact BitVec.extractLsb'_eq_self
    | succ index =>
      rw [show 8 * (count + 1 - 1 - (index + 1)) = 8 * (count - 1 - index) by omega,
        BitVec.extractLsb'_append_eq_of_add_le (by omega)]
      rw [ih (start + 1) index (by omega)]
      congr 1
      omega

def octets (m : Reader) (a : Address) (i : Nat) := m.byte (a + BitVec.ofNat 64 i)

theorem packed_node (m : Reader) (a : Address) :
    Reference.Closer.pack (octets m a) 0 32 = m.node a := by
  apply id_ext
  intro i fit
  have h := pack_octet (octets m a) 0 32 i fit
  rw [Nat.zero_add] at h
  exact h.trans (m.network _ _ fit).symm

def peerSlot (m : Reader) (base : Address) (i : Nat) : Candidate :=
  let a := slotAddress base i
  ⟨peerAt m a,m.word (a + 104#64)⟩

def peerCount (m : Reader) (base : Address) := (m.word (base+48#64)).toNat

def peers (m : Reader) (base : Address) :=
  (List.range (peerCount m base)).map (peerSlot m base)

def lookupAt (m : Reader) (base : Address) : Lookup :=
  ⟨m.node base,m.word (base+40#64),peers m base⟩

def peerKeys (m : Reader) (base : Address) (i : Nat) := octets m (slotAddress base i)

theorem peers_length (m : Reader) (base : Address) : (peers m base).length = peerCount m base := by
  simp [peers]

theorem peer_search (m : Reader) (base needle : Address) (bound : peerCount m base ≤ 16) :
    SearchKeys (octets m needle) (peerKeys m base) (peerAt m needle) (peers m base) := by
  refine ⟨fun i hi => (m.network _ i hi).symm,?_,by rwa [peers_length]⟩
  intro i hi
  simp only [peers,List.getElem_map,List.getElem_range]
  exact fun j hj => (m.network _ j hj).symm

theorem peer_present {l : Layout} {idx : Nat} (v : l.Valid) (slot : l.lookupIndex = some idx)
    (m : Reader) (bound : peerCount m l.lookup ≤ 16) :
    result l.lookup (octets m l.view.base) (peerKeys m l.lookup) (peerCount m l.lookup) ≠ 0 ↔
      alreadyKnown (peerAt m l.view.base) (peers m l.lookup) = true := by
  simpa only [peers_length] using (peer_search m l.lookup l.view.base bound).present v slot

def insertion (m : Reader) (localId base node : Address) :=
  CandidateInsert.reference (m.node localId) (m.node base) (peerAt m node) (peers m base)

end Discv5.NodesRecord
