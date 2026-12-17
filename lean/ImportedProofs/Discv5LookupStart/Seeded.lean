import ImportedProofs.Discv5LookupStart.Nodes

namespace Discv5.LookupStart
open RequestDispatch
open SendMessage (Layout Within offset_within)
open Crypto.Baseline (Address Region)
open LookupAdvance (Identified Peers StateAt LookupEdit lookupArea candidateArea lookup_inside)
open CandidateInsert (Candidate)
open SendMessage.Layout (atOffset)
open PacketEncode (SameBytes)
open Arm64 (Memory)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

open LookupAdvance (Remaining Peer)

def slotBase (l : Layout) (k : Fin 4) (n : Nat) :=
  Reference.CandidateFind.slotAddress (lookupArea l k).base n

theorem slot_base (l : Layout) (k : Fin 4) (j : Fin 16) :
    slotBase l k j.val = (candidateArea l k j).base := by
  rw [slotBase,Reference.CandidateFind.slotAddress,Reference.CandidateFind.slotSize,
    Reference.CandidateFind.arrayOffset,Nat.mul_comm j.val]
  simp only [candidateArea,lookupArea,atOffset,Nat.add_assoc,BitVec.ofNat_add,BitVec.add_assoc]

structure Filled (l : Layout) (i : Input) (k : Fin 4) (n : Nat) (m : Memory) : Prop where
  size : m.read64 ((lookupArea l k).base+48) = BitVec.ofNat 64 (seededPrefix i n).length
  slots : ∀ r c, (seededPrefix i n)[r]? = some c →
    NodeAt m (slotBase l k r) c.peer ∧ m.read64 (slotBase l k r+104) = c.state

structure Scanned (l : Layout) (i : Input) (book : Directory) (d : SendMessage.Input)
    (code : Address → Prop) (k : Fin 4) (n : Nat) (m : Memory) : Prop where
  hit : vacant i = some k
  state : StateAt l d code i.free m
  table : Table l i book m
  target : Identified m (lookupArea l k).base i.target
  live : m.read64 ((lookupArea l k).base+32) = 1
  found : m.read64 ((lookupArea l k).base+40) = 0
  entries : Filled l i k n m

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input}
  {m t : Memory} {n : Nat} {k : Fin 4} {code : Address → Prop}

theorem Filled.empty (size : m.read64 ((lookupArea l k).base+48) = 0) :
    Filled l i k 0 m := by
  exact ⟨size,by simp [seededPrefix]⟩

theorem Scanned.ready (h : Scanned l i book d code k NodeFind.slotCount m) :
    Remaining l (lookup i k) (recipients i book d) 0 m := by
  refine ⟨⟨h.target,h.found,h.entries.size,h.live⟩,?_,?_⟩
  · intro j c here
    change (seededPrefix i NodeFind.slotCount)[j.val]? = some c at here
    obtain ⟨raw,_⟩ := h.entries.slots _ _ here
    rw [slot_base] at raw
    obtain ⟨node,udp⟩ := h.table.addressed (List.mem_of_getElem? here) raw
    simp only [recipients,here]
    exact ⟨raw.id,by rw [raw.rest,tailBytes,List.length_map,List.length_range],raw.rest_at,node,udp⟩
  · intro j c _ here
    have flag := (h.entries.slots j.val c here).2
    rw [slot_base] at flag
    exact flag

theorem Scanned.skip (h : Scanned l i book d code k n m) (miss : (i.nodes n).marker ≠ 1) :
    Scanned l i book d code k (n+1) m := by
  have eq : seededPrefix i (n+1) = seededPrefix i n := by
    rw [seededPrefix_next,seed,if_neg miss]
  refine {h with entries := ⟨?_,?_⟩}
  · rw [eq]
    exact h.entries.size
  · rw [eq]
    exact h.entries.slots

theorem Table.fields (h : Table l i book m)
    (field : ∀ {off count : Nat}, off+count ≤ 238000 → 0 < count →
      SameBytes m t (atOffset l.stateArea off count)) : Table l i book t := by
  have keep (j : Nat) (small : j < NodeFind.slotCount) :
      SameBytes m t (memberArea l j) :=
    field (by change j < 442 at small; omega) (by decide)
  constructor
  · intro r hr
    have word := (field (off := 72) (count := 32) (by decide) (by decide)).octet r hr
    exact word.trans (h.localId r hr)
  · intro j hj
    exact ((keep j hj).octet 104 (by change 104 < 105; decide)).trans (h.flags j hj)
  · intro j hj marker
    obtain ⟨source,peer,udp⟩ := h.member j hj marker
    have same := keep j hj
    refine ⟨⟨?_,?_⟩,copy_node (fun r hr => same.octet r (by change r < 105; omega)) peer,udp⟩
    · intro r hr
      exact (same.octet r (by change r < 105; omega)).trans (source.id r hr)
    · rw [source.rest,tailBytes,tailBytes]
      apply List.map_congr_left
      intro r hr
      have small := List.mem_range.mp hr
      have eq := same.octet (32+r) (by change 32+r < 105; omega)
      rw [BitVec.ofNat_add,← BitVec.add_assoc] at eq
      exact eq.symm

theorem Table.edit (h : Table l i book m) (g : Space l d code)
    (e : LookupEdit l code k m t) : Table l i book t := h.fields (e.field g)

theorem Table.same (h : Table l i book m) (v : l.Valid d)
    (e : LookupAdvance.Unchanged l m t) : Table l i book t := by
  apply h.fields
  intro off count fit pos
  exact (e.state v).inside (offset_within v.state.1 (by change off+count ≤ 245392; omega) pos)

end Discv5.LookupStart
