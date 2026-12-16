import Proofs.Discv5NodesRecordState
import Proofs.Discv5NodesRecordAdmission
import Proofs.Discv5LogDistanceEthLib
import Proofs.Discv5OnAddNodePayload

namespace Discv5.NodesRecord

open Discv5.Baseline
open Discv5.OnAddNode (Inside window window_inside window_base)
open Discv5.LogDistance (NodeId)

def half (m : OnAddNode.Bytes) (p : Address) : Address :=
  (m (p+1) ++ m p).zeroExtend 64

def distancePtr (l : Layout) (i : Nat) := l.request.base + BitVec.ofNat 64 (140 + i*2)

/-- Packed distances start at byte 140. Only the counted entries have
defined values. Each comparison uses a zero-extended halfword. -/
structure DistancesAt (l : Layout) (m : OnAddNode.Bytes) (i : Nat) (ds : List Nat) : Prop where
  room : i + ds.length ≤ 3
  values : ∀ j (h : j < ds.length), (half m (distancePtr l (i+j))).toNat = ds[j]

structure RequestAt (l : Layout) (m : OnAddNode.Bytes) (q : Request) : Prop where
  count : (m (l.request.base + 136)).toNat = q.distances.length
  distances : DistancesAt l m 0 q.distances

variable {l : Layout} {m : OnAddNode.Bytes} {i : Nat} {x : Nat} {xs : List Nat}

theorem half_grant (valid : l.Valid) (inRange : i < 3) :
    Inside (⟨distancePtr l i,2⟩ : Region) l.request ∧ (distancePtr l i).toNat % 2 = 0 := by
  obtain ⟨⟨ok,_⟩,_,aligned⟩ := Layout.request_bounds valid
  have bound : 140 + i*2 < l.request.size := by change _ < 152; omega
  refine ⟨window_inside ok bound (by change _ ≤ 152; omega),?_⟩
  rw [distancePtr, window_base ok bound]
  omega

theorem distancePtr_succ (l : Layout) (i : Nat) : distancePtr l (i+1) = distancePtr l i + 2 := by
  unfold distancePtr
  rw [show 140 + (i+1)*2 = (140 + i*2) + 2 by omega,
    BitVec.ofNat_add (140 + i*2) 2, ← BitVec.add_assoc]
  rfl

theorem DistancesAt.head (a : DistancesAt l m i (x::xs)) :
    (half m (distancePtr l i)).toNat = x :=
  a.values 0 (Nat.succ_pos _)

theorem DistancesAt.tail (a : DistancesAt l m i (x::xs)) : DistancesAt l m (i+1) xs := by
  constructor
  · have room := a.room
    rw [List.length_cons] at room
    omega
  · intro j bound
    rw [show i+1+j = i+(j+1) by omega]
    exact a.values (j+1) (Nat.succ_lt_succ bound)

/-- Iterations from the count test to the back edge. On a hit there is
no decrement or further load. -/
inductive Scan (m : OnAddNode.Bytes) (needle : Address) :
    Address → Address → List Address → Bool → Prop where
  | done (p) : Scan m needle 0 p [] false
  | hit {k p : Address} :
      k ≠ 0 → half m p = needle → Scan m needle k p [p] true
  | step {k p : Address} {reads result} :
      k ≠ 0 → half m p ≠ needle → Scan m needle (k-1) (p+2) reads result →
      Scan m needle k p (p::reads) result

theorem Scan.unique {needle k p : Address} {tr tr' : List Address} {a b : Bool}
    (left : Scan m needle k p tr a) (right : Scan m needle k p tr' b) :
    tr = tr' ∧ a = b := by
  induction left generalizing tr' b with
  | done => cases right <;> first | contradiction | exact ⟨rfl,rfl⟩
  | hit => cases right <;> first | contradiction | exact ⟨rfl,rfl⟩
  | step _ _ _ ih =>
    cases right with
    | done => contradiction
    | hit => contradiction
    | step _ _ next =>
      obtain ⟨rfl,rfl⟩ := ih next
      exact ⟨rfl,rfl⟩

theorem DistancesAt.scan (a : DistancesAt l m i xs) (needle : Address) :
    ∃ tr, Scan m needle (BitVec.ofNat 64 xs.length) (distancePtr l i) tr
      (xs.contains needle.toNat) ∧ tr.length ≤ xs.length ∧
      ∀ p ∈ tr, ∃ j, i ≤ j ∧ j < i + xs.length ∧ p = distancePtr l j := by
  induction xs generalizing i with
  | nil => exact ⟨[], Scan.done _, Nat.le_refl _, by simp⟩
  | cons x xs ih =>
    have fit := a.room
    rw [List.length_cons] at fit ⊢
    have ne : BitVec.ofNat 64 (xs.length+1) ≠ 0 := by
      intro eq
      have z := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at z
      change _ = 0 at z
      omega
    have cmp : half m (distancePtr l i) = needle ↔ x = needle.toNat := by
      rw [← a.head]
      exact ⟨fun h => congrArg BitVec.toNat h, BitVec.eq_of_toNat_eq⟩
    by_cases hit : x = needle.toNat
    · have yes : (x::xs).contains needle.toNat = true := by simp [hit]
      rw [yes]
      refine ⟨[_],Scan.hit ne (cmp.mpr hit),by simp,?_⟩
      intro p mem
      rw [List.mem_singleton] at mem
      exact ⟨i, Nat.le_refl _, by omega, mem⟩
    · have no : (x::xs).contains needle.toNat = xs.contains needle.toNat := by
        simp [Ne.symm hit]
      rw [no]
      obtain ⟨tr,run,limit,reads⟩ := ih a.tail
      rw [distancePtr_succ] at run
      refine ⟨_::tr,Scan.step ne (mt cmp.mp hit) ?_,by simpa using limit,?_⟩
      · rw [BitVec.ofNat_add,show BitVec.ofNat 64 1 = (1 : Address) from rfl,BitVec.add_sub_cancel]
        exact run
      · intro p mem
        rcases List.mem_cons.mp mem with e|e
        · exact ⟨i,Nat.le_refl _,by omega,e⟩
        · obtain ⟨j,lo,hi,rfl⟩ := reads p e
          exact ⟨j,by omega,by omega,rfl⟩

theorem RequestAt.search {q : Request} (a : RequestAt l m q) (id : NodeId)
    (valid : l.Valid) :
    ∃ tr, Scan m (BitVec.ofNat 64 (LogDistance.reference q.responder id))
      ((m (l.request.base+136)).zeroExtend 64) (l.request.base+140) tr (requested q id) ∧
      tr.length ≤ 3 ∧ ∀ p ∈ tr, Inside (⟨p,2⟩ : Region) l.request ∧ p.toNat % 2 = 0 := by
  let d := LogDistance.reference q.responder id
  have bound : d ≤ 256 := by
    unfold d
    rw [LogDistance.reference_as_bits]
    exact LogDistance.bitLength_bound _ 256
  have count : (m (l.request.base+136)).zeroExtend 64 = BitVec.ofNat 64 q.distances.length := by
    rw [← a.count,BitVec.ofNat_toNat]
  obtain ⟨tr,run,limit,reads⟩ := a.distances.scan (BitVec.ofNat 64 d)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d < 2^64)] at run
  rw [count]
  have fit := a.distances.room
  refine ⟨tr,run,by omega,?_⟩
  intro p mem
  obtain ⟨j,_,hi,rfl⟩ := reads p mem
  exact half_grant valid (by omega)

end Discv5.NodesRecord
