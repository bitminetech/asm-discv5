import ImportedProofs.Discv5LookupStart.Seeded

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

def value (m : Memory) (q : Address) : LogDistance.NodeId :=
  Reference.Closer.pack (fun j => m.read8 (q+BitVec.ofNat 64 j)) 0 32

def record (m : Memory) (q : Address) : CandidateInsert.Node :=
  ⟨value m q,tailBytes m q⟩

def candidate (l : Layout) (k : Fin 4) (m : Memory) (n : Nat) : Candidate :=
  ⟨record m (slotBase l k n),m.read64 (slotBase l k n+104)⟩

def contents (l : Layout) (k : Fin 4) (m : Memory) :=
  (List.range (m.read64 ((lookupArea l k).base+48)).toNat).map (candidate l k m)

variable {l : Layout} {k : Fin 4} {i : Input} {m : Memory} {q : Address}
  {n : Nat} {a : CandidateInsert.Node} {id : LogDistance.NodeId}

theorem identified_value (m : Memory) (q : Address) : Identified m q (value m q) := by
  intro j hj
  have eq := pack_octet (fun r => m.read8 (q+BitVec.ofNat 64 r)) 0 32 j hj
  rw [Nat.zero_add,Nat.mul_comm 8 (32-1-j)] at eq
  exact eq.symm

theorem unique_id (h : Identified m q id) : value m q = id := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have idx : 31-j/8 < 32 := by omega
  have eq := (identified_value m q _ idx).symm.trans (h _ idx)
  unfold LookupAdvance.targetByte at eq
  have e := congrArg (fun w : BitVec 8 => w.getLsbD (j%8)) eq
  have bound : j%8 < 8 := by omega
  simp only [BitVec.getLsbD_extractLsb',bound,decide_true,Bool.true_and] at e
  rw [show (31-(31-j/8))*8+j%8 = j by omega] at e
  exact e

theorem record_eq : record m q = a ↔ NodeAt m q a := by
  constructor
  · rintro rfl
    exact ⟨identified_value _ _,rfl⟩
  · intro data
    rw [record,unique_id data.id,← data.rest]

theorem contents_eq : contents l k m = seededPrefix i n ↔ Filled l i k n m := by
  have small := (seededPrefix_seeded i n).1
  constructor
  · intro eq
    have size := congrArg List.length eq
    rw [contents,List.length_map,List.length_range] at size
    refine ⟨by rw [← size,BitVec.ofNat_toNat,BitVec.setWidth_eq],?_⟩
    intro r c hit
    have bound := List.getElem?_eq_some_iff.mp hit
    rw [← eq,contents,List.getElem?_map,List.getElem?_range (by rw [size]; exact bound.choose)] at hit
    have e := Option.some.inj hit
    subst c
    exact ⟨record_eq.mp rfl,rfl⟩
  · intro data
    have count := data.size
    rw [contents,count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    apply List.ext_getElem
    · simp
    intro r _ bound
    rw [List.getElem_map,List.getElem_range]
    obtain ⟨node,flag⟩ := data.slots r _ (List.getElem?_eq_getElem bound)
    rw [candidate,record_eq.mpr node,flag]

end Discv5.LookupStart
