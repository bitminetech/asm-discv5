import ImportedProofs.Discv5OnPong.Space

namespace Discv5.OnPong
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open SendMessage (Word Layout)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

open SendMessage (Within offset_within offsets_apart offset_nat workPrefix)
open SendMessage.Layout (atOffset)
open Crypto.Baseline (Address Region)
open PacketEncode (SameBytes)
open Arm64 (Memory)
open NodesSend (selectorAt)

variable {l : Layout} {i : Input} {d : SendMessage.Input} {m n t : Memory}
  {q : Word} {k j : Nat}

open Reference.MsgField (EncodedTail recordAddress)
open Copy.ARM64 (readBytes readBytes_length)

variable {a : Query} {x : Item}


open LookupAdvance (Unchanged lookupArea)
open RequestEnd (nodeAreaAt node_inside)

variable {code : Address → Prop}

def bytesAt (m : Memory) (q : Word) (k : Nat) := m.read8 (q + BitVec.ofNat 64 k)

def row (m : Memory) (q : Word) : RequestMatch.Slot :=
  ⟨m.read8 (q+124),m.read8 (q+125),m.read64 (q+104),bytesAt m q,bytesAt m (q+72)⟩

def readId (l : Layout) (m : Memory) :=
  (readBytes m (l.scratch.base+64) 8).map UInt8.ofBitVec

def available (i : Input) (j : Nat) : List (Fin 32) :=
  (List.finRange 32).filter fun r => r.val == j || (i.requests r.val).marker == 0

theorem available_sorted (i : Input) (j : Nat) :
    (available i j).Pairwise (fun a b => a.val < b.val) := by
  apply List.Pairwise.filter
  decide +kernel

theorem available_mem (i : Input) (r a : Fin 32) :
    a ∈ available i r.val ↔ a = r ∨ (i.requests a.val).marker = 0 := by
  simp [available,Fin.ext_iff]

/-- Only the timer's CHECK requests carry type PING. They never advance a
    lookup. The unused lookup data is initialized independently of memory. -/
def ending (l : Layout) (i : Input) (d : SendMessage.Input) (j : Nat) : RequestEnd.Input :=
  ⟨(record l j).base,2,1,(i.requests j).nodeId,d.now,l.state+2096,i.peers,
    (lookupArea l 0).base,⟨0,0,0,0,[],available i j,d.capacity,d.used⟩⟩

def after (i : Input) (d : SendMessage.Input) : SendMessage.Input :=
  match publish i.query d.capacity d.used with
  | none => d
  | some (_,slot) => {d with used := slot.usedAfter}

def member (l : Layout) (k : Nat) := (ask l k).node

theorem member_base (l : Layout) (k : Nat) : (nodeAreaAt l k).base = member l k := by
  change l.state + BitVec.ofNat 64 (2096+448*k) = l.state+2096+BitVec.ofNat 64 (448*k)
  rw [BitVec.ofNat_add,← BitVec.add_assoc]
  rfl

structure Routing (l : Layout) (i : Input) (d : SendMessage.Input) (m : Memory) : Prop where
  slots : ∀ j < 32, Agrees (row m (record l j).base) (i.requests j)
  checks : ∀ j < 32, (i.requests j).marker ≠ 0 → (i.requests j).kind = 1 →
    m.read8 ((record l j).base+126) = 2
  peers : ∀ k < NodeFind.slotCount, RequestEnd.NodeAt m (member l k) (i.peers k)
  stored : ∀ k < NodeFind.slotCount, m.read64 (member l k+112) = i.stored k
  destination : ∀ seq j, accept i = some (seq,j) → ∀ k, refresh i seq j = some k →
    Node m (member l k) d

structure Supplied (l : Layout) (i : Input) (d : SendMessage.Input) (m : Memory) : Prop where
  valid : l.Valid d
  data : Core m l d
  decoded : Decoded m l i.query
  routing : Routing l i d m
  size : (m.read64 (l.scratch.base+72)).toNat = i.id.length
  bounded : i.id.length ≤ 8
  id : i.id.length = 8 → readId l m = i.id
  sender : SameId (bytesAt m (l.scratch.base+176)) i.sender
  source : SameId (bytesAt m (l.scratch.base+32)) i.source

theorem member_in (v : l.Valid d) (lt : k < NodeFind.slotCount) :
    Within ⟨member l k,448⟩ l.stateArea := by
  rw [← member_base]
  exact node_inside v lt

theorem refresh_valid {seq : Word} (hit : refresh i seq j = some k) :
    k < NodeFind.slotCount ∧ (i.stored k).toNat < seq.toNat := by
  unfold refresh at hit
  cases e : NodeFind.reference i.nodes (i.requests j).nodeId with
  | none => simp [e,bind,Option.bind] at hit
  | some r =>
    simp only [e,bind,Option.bind] at hit
    split at hit
    · cases hit
      exact ⟨((NodeFind.reference_is_first _ _ _).mp e).1,by assumption⟩
    · contradiction

end Discv5.OnPong
