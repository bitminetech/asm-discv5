import Proofs.Discv5NodesRecordState
import Proofs.Discv5NodesRecordCandidate

namespace Discv5.NodesRecord

open Discv5.Baseline Discv5.LogDistance
open Discv5.Reference (byteEqual byteEqual_eq_one_iff)
open Discv5.Reference.CandidateFind (slotAddress idMatches find result)
open Discv5.CandidateInsert (Candidate Node alreadyKnown)
open Discv5.OnAddNode (window_base)

def Encodes (a : Nat → BitVec 8) (id : NodeId) : Prop :=
  ∀ i, i < 32 → a i = NodeAdd.idBytes id i

theorem Encodes.equal {a b : Nat → BitVec 8} {x y : NodeId}
    (left : Encodes a x) (right : Encodes b y) : byteEqual a b 32 = 1 ↔ x = y := by
  rw [byteEqual_eq_one_iff]
  constructor
  · intro same
    apply BitVec.eq_of_getLsbD_eq
    intro bit inside
    let index := 31 - bit / 8
    have fit : index < 32 := by dsimp [index]; omega
    have offset : 8 * (31 - index) + bit % 8 = bit := by dsimp [index]; omega
    have lanes := same index fit
    rw [left index fit,right index fit] at lanes
    have eq := congrArg (fun b : BitVec 8 => b.getLsbD (bit % 8)) lanes
    simpa only [NodeAdd.idBytes,BitVec.getLsbD_extractLsb',Nat.mod_lt bit (by decide : 0 < 8),
      decide_true,Bool.true_and,offset] using eq
  · rintro rfl i fit
    rw [left i fit,right i fit]

theorem Encodes.different {a b : Nat → BitVec 8} {x y : NodeId}
    (left : Encodes a x) (right : Encodes b y) : byteEqual a b 32 = 0 ↔ x ≠ y := by
  change _ ↔ ¬ x = y
  rw [← left.equal right]
  unfold byteEqual
  split <;> decide

theorem slot_nonzero {l : Layout} {idx i : Nat} (valid : l.Valid)
    (slot : l.lookupIndex = some idx) (bound : i < 16) :
    slotAddress l.lookup i ≠ 0 := by
  obtain ⟨⟨ok,_⟩,base,_⟩ := Layout.lookup_bounds valid slot
  have off : 56 + i*112 < (l.lookupSlot idx).size := by change _ < 1848; omega
  have addr : (slotAddress l.lookup i).toNat = l.lookup.toNat + (56 + i*112) := by
    rw [← base]
    exact window_base ok off
  intro zero
  rw [zero] at addr
  change 0 = _ at addr
  omega

structure SearchKeys (query : Nat → BitVec 8) (ids : Nat → Nat → BitVec 8)
    (node : Node) (active : List Candidate) : Prop where
  key : Encodes query node.id
  slots : ∀ i (h : i < active.length), Encodes (ids i) active[i].peer.id
  capacity : active.length ≤ 16

variable {query : Nat → BitVec 8} {ids : Nat → Nat → BitVec 8}
    {node : Node} {active : List Candidate} (keys : SearchKeys query ids node active)
include keys

theorem SearchKeys.matches (i : Nat) (bound : i < active.length) :
    idMatches query ids i = true ↔ active[i].peer.id = node.id := by
  unfold idMatches
  rw [beq_iff_eq]
  exact (keys.slots i bound).equal keys.key

theorem SearchKeys.present {l : Layout} {idx : Nat} (valid : l.Valid)
    (slot : l.lookupIndex = some idx) :
    result l.lookup query ids active.length ≠ 0 ↔ alreadyKnown node active = true := by
  rw [alreadyKnown, List.any_eq_true, result]
  cases h : Discv5.Reference.CandidateFind.find query ids active.length with
  | none =>
    constructor
    · intro ne
      exact (ne rfl).elim
    · rintro ⟨entry,mem,eq⟩
      obtain ⟨i,bound,rfl⟩ := List.mem_iff_getElem.mp mem
      have hit := (keys.matches i bound).mpr (beq_iff_eq.mp eq)
      exact (List.find?_eq_none.mp h i (List.mem_range.mpr bound) hit).elim
  | some j =>
    have bound : j < active.length := List.mem_range.mp (List.mem_of_find?_eq_some h)
    constructor
    · intro _
      exact ⟨active[j],List.getElem_mem bound,beq_iff_eq.mpr
        ((keys.matches j bound).mp (List.find?_some h))⟩
    · intro _
      exact slot_nonzero valid slot (Nat.lt_of_lt_of_le bound keys.capacity)

end Discv5.NodesRecord
