import ImportedProofs.Discv5OnMessagePacket.Stable
import ImportedProofs.Discv5OnMessagePacket.MintFrame
import ImportedProofs.Discv5OnMessagePacket.QueueData

namespace Discv5.OnMessagePacket

open Arm64 (Memory)
open SendMessage (Layout work_field)
open PacketEncode (SameBytes)
open SendWhoareyou (slot_size)

variable {l : Layout} {d : SendMessage.Input} {i : Input} {m n : Memory}

theorem MintSource.stable (before : MintSource l i m) (frame : Reply.Stable l m n) :
    MintSource l i n := by
  have state : SameBytes m n ⟨l.state,228784⟩ := by
    have part := frame.state.slice (off := 0) (len := 228784) (by change 228784 ≤ 245392; decide)
    simpa only [Layout.stateArea,BitVec.add_zero] using part
  have node (k : Nat) (hk : k < 442) : SameBytes m n ⟨nodeBase l k,448⟩ :=
    (state.slice (off := 2096) (len := 442*448) (by change 2096+442*448 ≤ 228784; decide)).slice
      (off := k*448) (by change k*448+448 ≤ 442*448; omega)
  refine ⟨?_,fun k hk => ((node k hk).octet 104 (by change 104 < 448; decide)).trans (before.marker k hk),
    fun k hk j hj => ((node k hk).octet j (by change j < 448; omega)).trans (before.peer k hk j hj),
    fun k hk => ((node k hk).word 112 (by change 112+8 ≤ 448; decide)).trans (before.sequence k hk),?_,
    (state.word 144 (by change 144+8 ≤ 228784; decide)).trans before.counter⟩
  · refine Eq.trans ?_ before.nonce
    simp only [nativeMint]
    apply congrArg (Vector.ofFn (n := 12))
    funext k
    exact congrArg UInt8.ofBitVec
      ((work_field frame.work (k := 152) (len := 12) (by decide)).octet _ k.isLt)
  · refine Eq.trans ?_ before.seed
    funext k
    exact (state.slice (off := 112) (len := 32) (by change 112+32 ≤ 228784; decide)).octet _ k.isLt

theorem Recorded.transfer {j : Nat} {c : SendWhoareyou.Challenge}
    (record : Recorded m.read8 (challengeSlot l j).base c)
    (same : SameBytes m n (challengeSlot l j)) :
    Recorded n.read8 (challengeSlot l j).base c := by
  have len : (challengeSlot l j).bytes = 136 := rfl
  refine ⟨fun k => (same.octet k.val (by have := k.isLt; omega)).trans (record.sender k),
    fun k => ((same.slice (off := 32) (len := 32) (by omega)).octet _ k.isLt).trans
      (record.address k),record.wellFormed,?_⟩
  intro k hk
  exact ((same.slice (off := 72) (len := 63) (by omega)).octet k
    (by rw [slot_size] at hk; exact hk)).trans (record.body k hk)

theorem ChallengeView.stable {slots : Nat → ChallengeFind.Slot} (v : l.Valid d) (before : ChallengeView l i slots m)
    (frame : Reply.Stable l m n) : ChallengeView l i slots n := by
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

structure Ingress (l : Layout) (i : Input) (d : SendMessage.Input) (m : Memory) : Prop where
  outbound : Reply.Before m l d
  scan : ChallengeView l i i.slots m
  pending : Pending l i m
  source : MintSource l i m

theorem Ingress.advance (v : l.Valid d) (start : Ingress l i d m)
    (frame : Reply.Stable l m n) : Ingress l i d n :=
  ⟨frame.before v start.outbound,start.scan.stable v frame,
    fun j hj ok => (start.pending j hj ok).transfer (frame.state.inside (challenge_slot v hj).1),
    start.source.stable frame⟩

end Discv5.OnMessagePacket
