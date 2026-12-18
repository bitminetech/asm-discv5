import ImportedProofs.Discv5OnHandshake.Lookup
import ImportedProofs.Discv5OnMessagePacket.Challenge

namespace Discv5.OnHandshake
open SendMessage (Layout SameField)
open OnMessagePacket (challengeSlot SlotAgreement memorySlot choice challenge_slot)
open Arm64 (Memory)

structure ChallengeView (l : Layout) (i : Input) (m : Memory) : Prop where
  state : m.read64 (l.scratch.base+8) = l.state
  clock : m.read64 (l.scratch.base+24) = i.now
  sender : SameField (fun k => m.read8 (l.scratch.base+176+BitVec.ofNat 64 k)) (bytes i.sender)
  endpoint : SameField (fun k => m.read8 (l.scratch.base+32+BitVec.ofNat 64 k)) (bytes i.endpoint)
  table : ∀ k < 32, SlotAgreement (memorySlot m (challengeSlot l k).base) (i.challenges k)

def timestamp (i : Input) (j : Nat) : Word :=
  if j ∈ (probe i).cleared then 0 else (i.challenges j).sent

theorem challenge_zero {l : Layout} {d : SendMessage.Input} {i : Input} (v : l.Valid d) :
    choice l (probe i) = 0 ↔ (probe i).selected = none := by
  unfold choice
  cases eq : (probe i).selected with
  | none => simp
  | some j =>
    have nz := (challenge_slot v (matching eq).1).2.2
    simp
    exact nz

theorem timestamp_preserved {i : Input} {j : Nat} (hit : (probe i).selected = some j) :
    timestamp i j = (i.challenges j).sent := if_neg (matching hit).2.2

end Discv5.OnHandshake
