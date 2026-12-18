import ImportedProofs.Discv5OnMessagePacket.Record

namespace Discv5.OnMessagePacket

open Arm64 (Memory)
open SendMessage (Layout SameField field_match)
open NodeFind (search qualifies)
open ChallengeNew (knownSequence)

set_option maxHeartbeats 1200000

def nodeBase (l : Layout) (k : Nat) := l.state + 2096 + BitVec.ofNat 64 (k*448)

def nativeMint (l : Layout) (m : Memory) : ChallengeNew.Input where
  sender j := m.read8 (l.scratch.base+176+BitVec.ofNat 64 j.val)
  endpoint j := m.read8 (l.scratch.base+32+BitVec.ofNat 64 j.val)
  clock := m.read64 (l.scratch.base+24)
  nonce := Vector.ofFn fun j => UInt8.ofBitVec (m.read8 (l.scratch.base+152+BitVec.ofNat 64 j.val))
  nodes k := ⟨m.read8 (nodeBase l k+104),fun j => m.read8 (nodeBase l k+BitVec.ofNat 64 j)⟩
  sequence k := m.read64 (nodeBase l k+112)
  randomKey j := m.read8 (l.state+112+BitVec.ofNat 64 j.val)
  randomCounter := m.read64 (l.state+144)

/-- Only the identifier, marker and sequence fields of the 442 actual nodes
    are inspected. In particular no bytes after the last node are fixed. -/
structure MintSource (l : Layout) (i : Input) (m : Memory) : Prop where
  nonce : (nativeMint l m).nonce = i.header.nonce
  marker : ∀ k < 442, ((nativeMint l m).nodes k).marker = (i.nodes k).marker
  peer : ∀ k < 442, SameField ((nativeMint l m).nodes k).identifier (i.nodes k).identifier
  sequence : ∀ k < 442, (nativeMint l m).sequence k = i.sequence k
  seed : (nativeMint l m).randomKey = i.randomKey
  counter : (nativeMint l m).randomCounter = i.counter

variable {l : Layout} {i : Input} {m : Memory} {slots : Nat → ChallengeFind.Slot}

theorem MintSource.number (src : MintSource l i m) (needle : Nat → Byte) :
    ((NodeFind.reference (nativeMint l m).nodes needle).map (nativeMint l m).sequence) =
      ((NodeFind.reference i.nodes needle).map i.sequence) := by
  suffices walk : ∀ n k, k+n ≤ 442 →
      (search (nativeMint l m).nodes needle k n).map (nativeMint l m).sequence =
      (search i.nodes needle k n).map i.sequence from walk 442 0 (by decide)
  intro n
  induction n with
  | zero => intro k _; rfl
  | succ n ih =>
    intro k h
    have hk : k < 442 := by omega
    have eq : qualifies needle ((nativeMint l m).nodes k) = qualifies needle (i.nodes k) := by
      unfold qualifies NodeFind.identifierSize
      rw [src.marker k hk,field_match (src.peer k hk) (show SameField needle needle from fun _ _ => rfl)]
    rw [search,search,eq]
    split
    · exact congrArg some (src.sequence k hk)
    · exact ih _ (by omega)

theorem MintSource.matches (src : MintSource l i m) (view : ChallengeView l i slots m) :
    ChallengeNew.reference (nativeMint l m) = ChallengeNew.reference (mint i) := by
  have sender : (nativeMint l m).sender = (mint i).sender := by
    funext j
    have h := view.sender j.val j.isLt
    rw [extend,dif_pos j.isLt] at h
    exact h
  have ep : (nativeMint l m).endpoint = (mint i).endpoint := by
    funext j
    have h := view.endpoint j.val j.isLt
    rw [extend,dif_pos j.isLt] at h
    exact h
  apply ChallengeNew.reference_disclosure
  refine ⟨sender,ep,view.clock,src.nonce,?_,?_,?_,src.counter⟩
  · rw [knownSequence,knownSequence]
    rw [sender]
    exact congrArg (fun r : Option Word => r.getD 0) (src.number (extend i.peer))
  · rw [src.seed,src.counter]
    rfl
  · rw [src.seed,src.counter]
    rfl

end Discv5.OnMessagePacket
