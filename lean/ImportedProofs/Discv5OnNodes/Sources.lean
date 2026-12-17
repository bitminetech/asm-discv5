import ImportedProofs.Discv5OnNodes.KeepState
import ImportedProofs.Discv5NodesRecord.Loan

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

open Arm64 (Memory)
open PacketEncode (SameBytes)
open OnAddNode (Reader)
open NodesRecord (Initial RequestAt Headers peerCount usedAt)
open OnPong (itemsArea)
variable {l : Layout} {i : Input} {d : SendMessage.Input} {m n : Memory}
  {x y : Item} {j k : Nat} {r : Reader}

def lookupAddr (l : Layout) (i : Input) :=
  ((selected i).map fun k => l.state + num (238000 + 1848*k)).getD 0

theorem lookup_addr (l : Layout) (i : Input) (j : Nat) (x : Item) :
    (visitLayout l i j x).lookup = lookupAddr l i := rfl

def distances (m : Memory) (ptr : Word) : List Nat :=
  let count := (m.read8 (ptr+136)).toNat
  List.ofFn fun k : Fin count =>
    (NodesRecord.half m.read8 (ptr + num (140 + k.val*2))).toNat

def sought (r : Reader) (m : Memory) (l : Layout) (i : Input) : NodesRecord.Request :=
  let ptr := (record l (indexOf i)).base
  ⟨r.node ptr, distances m ptr⟩

def BoundedRow (l : Layout) (i : Input) (m : Memory) :=
  ∀ k, selected i = some k → (m.read64 (lookupAddr l i+48)).toNat ≤ 16

/-- Only direct children need payload locations. The request carries three
    distance cells and each live lookup carries at most sixteen candidates. -/
structure Sources (l : Layout) (i : Input) (m : Memory) : Prop where
  request : (m.read8 ((record l (indexOf i)).base+136)).toNat ≤ 3
  limit : BoundedRow l i m
  fields : ∀ j x, Child i.query j x → ∃ p : Parsed (visitLayout l i j x), Fields p m
  spans : ∀ j x, Child i.query j x → counts l i.query m j = num (subtreeRecords x)

structure Views (r : Reader) (m : Memory) : Prop where
  byte : r.byte = m.read8
  word : ∀ a, r.word a = m.read64 a

theorem Sources.packed (h : Sources l i m) (v : Views r m) (j : Nat) (x : Item) :
    RequestAt (visitLayout l i j x) r.byte (sought r m l i) := by
  rw [v.byte]
  have eq : (sought r m l i).distances.length =
      (m.read8 ((record l (indexOf i)).base+136)).toNat := by
    simp [sought,distances]
  refine ⟨eq.symm,?_,?_⟩
  · rw [eq,Nat.zero_add]
    exact h.request
  · intro k hk
    simp only [sought,distances,List.getElem_ofFn,NodesRecord.distancePtr,request_addr,Nat.zero_add]

theorem Views.used (v : Views r m) (valid : l.Valid d) (c : Core m l d) (i : Input) (j : Nat) (x : Item) :
    usedAt (visitLayout l i j x) r = d.used := by
  change (r.word (l.actions.base+16)).toNat = d.used
  have bound := valid.capacityFits
  have room := valid.capacity
  rw [v.word,c.used,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem Views.headers (v : Views r m) (valid : l.Valid d) (c : Core m l d) (i : Input) (j : Nat) (x : Item) :
    Headers (visitLayout l i j x) r := by
  refine ⟨valid.scratchFits,?_,?_,?_⟩
  · rw [v.word]; exact c.size
  · rw [v.used valid c]
    change 24 + d.used ≤ l.actions.bytes
    rw [valid.queue]
    exact valid.capacity
  · rw [v.used valid c]; exact valid.aligned.2

theorem Sources.init (h : Sources l i m) (v : Views r m)
    (valid : l.Valid d) (c : Core m l d) (j : Nat) (x : Item) :
    Initial (visitLayout l i j x) r (sought r m l i) := by
  refine ⟨?_,?_,?_,rfl,h.packed v j x,?_⟩
  · rw [v.word]; exact c.state
  · rw [v.word]; exact c.ptr
  · change (r.word l.actions.base).toNat = l.actions.bytes
    rw [v.word,c.capacity,BitVec.toNat_ofNat,Nat.mod_eq_of_lt valid.capacityFits,valid.queue]
  · intro idx pick
    rw [peerCount,v.word,lookup_addr]
    exact h.limit idx pick

theorem Views.bounded (v : Views r m) (h : ∀ k, (visitLayout l i j x).lookupIndex = some k →
    peerCount r (visitLayout l i j x).lookup ≤ 16) : BoundedRow l i m := by
  intro k hit
  rw [← v.word]
  exact h k hit

end Discv5.OnNodes
