import ImportedProofs.Discv5LookupAdvance.Stable

namespace Discv5.LookupAdvance
open CandidateInsert (Candidate)
open RequestDispatch
open SendMessage (Layout)
open Arm64 (Memory)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

open Crypto.Baseline (Address Region)
open PacketEncode (SameBytes)
open SendMessage (Within offset_within offsets_apart)
open SendMessage.Layout (atOffset)

abbrev Peers := Fin 16 → SendMessage.Input

def headArea (l : Layout) (k : Fin 4) := atOffset (lookupArea l k) 0 56

def nodeArea (l : Layout) (k : Fin 4) (j : Fin 16) :=
  atOffset (lookupArea l k) (56+112*j.val) 104

def flagArea (l : Layout) (k : Fin 4) (j : Fin 16) :=
  atOffset (lookupArea l k) (56+112*j.val+104) 8

theorem head_base (l : Layout) (k : Fin 4) : (headArea l k).base = (lookupArea l k).base :=
  BitVec.add_zero _

theorem node_base (l : Layout) (k : Fin 4) (j : Fin 16) :
    (nodeArea l k j).base = (candidateArea l k j).base := by
  simp only [nodeArea,candidateArea,lookupArea,atOffset,Nat.add_assoc,BitVec.ofNat_add,BitVec.add_assoc]

theorem flag_base (l : Layout) (k : Fin 4) (j : Fin 16) :
    (flagArea l k j).base = (candidateArea l k j).base + 104 := by
  rw [← node_base]
  simp only [flagArea,nodeArea,atOffset,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem head_in (l : Layout) (k : Fin 4) (h : (lookupArea l k).Valid) :
    Within (headArea l k) (lookupArea l k) := offset_within h (by change 0+56 ≤ 1848; decide) (by decide)

theorem node_in {l : Layout} {k : Fin 4} (j : Fin 16) (h : (lookupArea l k).Valid) :
    Within (nodeArea l k j) (lookupArea l k) :=
  offset_within h (by change 56+112*j.val+104 ≤ 1848; omega) (by decide)

theorem flag_in {l : Layout} {k : Fin 4} (j : Fin 16) (h : (lookupArea l k).Valid) :
    Within (flagArea l k j) (lookupArea l k) :=
  offset_within h (by change 56+112*j.val+104+8 ≤ 1848; omega) (by decide)

def Identified (m : Memory) (q : Word) (id : LogDistance.NodeId) :=
  ∀ n < 32, m.read8 (q+BitVec.ofNat 64 n) = targetByte id n

structure Header (l : Layout) (i : Input) (m : Memory) : Prop where
  target : Identified m (lookupArea l i.lookup).base i.target
  found : m.read64 ((lookupArea l i.lookup).base+40) = i.found
  size : m.read64 ((lookupArea l i.lookup).base+48) = BitVec.ofNat 64 i.candidates.length
  active : m.read64 ((lookupArea l i.lookup).base+32) = i.active

structure Peer (l : Layout) (k : Fin 4) (j : Fin 16) (c : Candidate)
    (peer : SendMessage.Input) (m : Memory) : Prop where
  id : Identified m (candidateArea l k j).base c.peer.id
  width : c.peer.publicKeyAndEndpoint.length = 72
  rest : ∀ n < 72, c.peer.publicKeyAndEndpoint[n]? =
    some (m.read8 ((candidateArea l k j).base+32+BitVec.ofNat 64 n))
  node : Node m (candidateArea l k j).base peer
  udp : peer.destination.wellFormed

structure Remaining (l : Layout) (i : Input) (peers : Peers) (pos : Nat) (m : Memory) : Prop where
  header : Header l i m
  peer : ∀ (j : Fin 16) c, i.candidates[j.val]? = some c →
    Peer l i.lookup j c (peers j) m
  flags : ∀ (j : Fin 16) c, pos ≤ j.val → i.candidates[j.val]? = some c →
    m.read64 ((candidateArea l i.lookup j).base + 104) = c.state

variable {l : Layout} {i : Input} {peers : Peers} {pos : Nat} {m n : Memory}
  {j : Fin 16} {k : Fin 4} {c : Candidate} {d : SendMessage.Input}

theorem Header.keep (data : Header l i m) (same : SameBytes m n (headArea l i.lookup)) :
    Header l i n := by
  have a := same.word 40 (by change 40+8 ≤ 56; decide)
  have b := same.word 48 (by change 48+8 ≤ 56; decide)
  have f := same.word 32 (by change 32+8 ≤ 56; decide)
  rw [head_base] at a b f
  refine ⟨?_,a.trans data.found,b.trans data.size,f.trans data.active⟩
  intro r hr
  have eq := same.octet r (by change r < 56; omega)
  rw [head_base] at eq
  exact eq.trans (data.target r hr)

theorem Peer.keep (h : Peer l k j c d m) (same : SameBytes m n (nodeArea l k j)) :
    Peer l k j c d n := by
  have eq (r : Nat) (hr : r < 104) :
      n.read8 ((candidateArea l k j).base+BitVec.ofNat 64 r) =
      m.read8 ((candidateArea l k j).base+BitVec.ofNat 64 r) := by
    rw [← node_base]
    exact same.octet r hr
  refine ⟨fun r hr => (eq r (by omega)).trans (h.id r hr),h.width,?_,⟨?_,?_⟩,h.udp⟩
  · intro r hr
    have kept := eq (32+r) (by omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at kept
    exact (h.rest r hr).trans (congrArg some kept.symm)
  · rw [← node_base]
    exact same.initial_bytes (by change d.peer.toList.length ≤ 104; simp)
      (by rw [node_base]; exact h.node.peer)
  · intro r
    have kept := eq (72+r.val) (by omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at kept
    exact kept.trans (h.node.endpoint r)

end Discv5.LookupAdvance
