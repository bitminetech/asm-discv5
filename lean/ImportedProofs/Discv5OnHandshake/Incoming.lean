import ImportedProofs.Discv5OnHandshake.Pending

namespace Discv5.OnHandshake

open Arm64 (Memory)
open SendMessage (Layout work_field)
open PacketEncode (SameBytes)
open OnMessagePacket (challengeSlot challenge_slot)

variable {l : Layout} {d : SendMessage.Input} {i : Input} {m n : Memory}

theorem ChallengeView.stable (v : l.Valid d) (before : ChallengeView l i m)
    (frame : Reply.Stable l m n) : ChallengeView l i n := by
  refine ⟨((work_field frame.work (k := 8) (len := 8) (by decide)).first
      (Nat.le_refl _)).trans before.state,
    ((work_field frame.work (k := 24) (len := 8) (by decide)).first
      (Nat.le_refl _)).trans before.clock,
    fun k hk => ((work_field frame.work (k := 176) (len := 32) (by decide)).octet k hk).trans
      (before.sender k hk),
    fun k hk => ((work_field frame.work (k := 32) (len := 32) (by decide)).octet k hk).trans
      (before.endpoint k hk),?_⟩
  intro j hj
  have same : SameBytes m n (challengeSlot l j) := frame.state.inside (challenge_slot v hj).1
  have len : (challengeSlot l j).bytes = 136 := rfl
  have old := before.table j hj
  exact ⟨(same.word 64 (by omega)).trans old.sent,
    fun k hk => (same.octet k (by omega)).trans (old.sender k hk),
    fun k hk => ((same.slice (off := 32) (len := 32) (by omega)).octet k hk).trans
      (old.endpoint k hk)⟩

end Discv5.OnHandshake
