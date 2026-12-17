import Proofs.Discv5RequestEndDispatch
import Proofs.Discv5NodeFindReference
import ImportedProofs.Discv5RequestDispatch.Chain

namespace Discv5.RequestEnd
open RequestDispatch
open LookupAdvance (Word)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

def peer (i : Input) := NodeFind.reference (fun j => (i.peers j).slot) i.id

def dropPeer (p : Peer) := p.live = 0 ∨ 3 ≤ p.failures.toNat + 1
instance (p : Peer) : Decidable (dropPeer p) := by unfold dropPeer; infer_instance

def cleared (i : Input) : Store := .byte (i.request+124) 0
def peerBase (i : Input) (j : Nat) := Reference.NodeRemove.slotAddress i.nodes j
def finished (i : Input) (j : Nat) : Store := .byte (peerBase i j+108) 0
def accepted (i : Input) (j : Nat) : List Store :=
  [.byte (peerBase i j+106) 1,.byte (peerBase i j+107) 0]
def failed (i : Input) (j : Nat) : List Store :=
  [.byte (peerBase i j+107) ((i.peers j).failures+1),.word (peerBase i j+128) i.now]
def eviction (i : Input) (j : Nat) :=
  Reference.NodeRemove.stores (fun k => (i.peers k).routing) i.nodes j i.now
def reply (i : Input) (j : Nat) : Store :=
  .word (Reference.CandidateFind.slotAddress i.lookupBase j + 104) (answer i)
def nextLookup (i : Input) : Option Nat → LookupAdvance.Input
  | none => i.lookup
  | some j => updated i j
def replies (i : Input) : Option Nat → List Store
  | none => []
  | some j => [reply i j]

theorem peer_bound {i : Input} {j : Nat} (h : peer i = some j) :
    j < NodeFind.slotCount ∧ (i.peers j).marker ≠ 0 := by
  have hit := (NodeFind.reference_is_first _ _ j).mp h
  exact ⟨hit.1,hit.2.1⟩

theorem peer_result {i : Input} {j : Nat} (purpose : i.purpose = 2) (hit : peer i = some j) :
    reference i = ⟨cleared i :: finished i j ::
      (if i.success ≠ 0 then accepted i j
        else failed i j ++ if dropPeer (i.peers j) then eviction i j else []),none⟩ := by
  have count := (removal_count (i.peers j).failures).2.2
  unfold peer at hit
  simp only [reference,follow,purpose,if_true,hit,Option.map_some,Option.getD_some,checked,count]
  rfl

theorem lookup_result {i : Input} {a : Option Nat} (purpose : i.purpose = 1)
    (active : i.lookup.active ≠ 0) (hit : candidate i = a) :
    reference i = ⟨cleared i :: replies i a,some (nextLookup i a)⟩ := by
  have other : i.purpose ≠ 2 := by rw [purpose]; decide
  simp only [reference,follow,if_neg other,if_pos (And.intro purpose active),hit]
  cases a <;> rfl

inductive Local where
  | enter
  | dispatch
  | check
  | capture (j : Nat)
  | good (j : Nat)
  | bad (j : Nat)
  | removed
  | lookup
  | locate
  | found
  | respond (j : Nat)
  | leave

inductive Op where
  | body (part : Local)
  | find
  | remove (j : Nat)
  | search
  | advance (a : Option Nat)

def peerOps (i : Input) : Option Nat → List Op
  | none => []
  | some j => .body (.capture j) ::
    if i.success ≠ 0 then [.body (.good j)]
    else .body (.bad j) :: if dropPeer (i.peers j) then [.remove j,.body .removed] else []

def lookupOps (i : Input) : List Op :=
  if i.purpose = 1 then .body .locate ::
    if i.lookup.active ≠ 0 then .search :: .body .found ::
      match candidate i with
      | none => [.advance none]
      | some j => [.body (.respond j),.advance (some j)]
    else []
  else []

def route (i : Input) : List Op :=
  .body .enter :: .body .dispatch ::
    ((if i.purpose = 2 then .find :: .body .check :: peerOps i (peer i)
      else .body .lookup :: lookupOps i) ++ [.body .leave])

theorem route_bound (i : Input) : (route i).length ≤ 9 := by
  unfold route
  split
  · cases peer i <;> simp only [peerOps]
    all_goals (repeat' split) <;> simp
  · unfold lookupOps
    (repeat' split) <;> simp

end Discv5.RequestEnd
