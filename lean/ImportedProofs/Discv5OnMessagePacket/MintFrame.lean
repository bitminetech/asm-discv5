import ImportedProofs.Discv5OnMessagePacket.Mint

namespace Discv5.OnMessagePacket

open Arm64 (Memory)
open SendMessage (Layout Within offset_within offsets_apart)
open SendMessage.Layout (atOffset)
open PacketEncode (SameBytes)

variable {l : Layout} {i : Input} {m n : Memory} {d : SendMessage.Input}

theorem ScanFrame.before_table (keep : ScanFrame l m n) (valid : l.Valid d) :
    SameBytes m n (atOffset l.stateArea 0 228784) := by
  have prev := offset_within valid.state.1 (show 0+228784 ≤ l.stateArea.bytes by
    change 228784 ≤ 245392; decide) (by decide)
  have apart : (atOffset l.stateArea 0 228784).Disjoint (challengeTable l) :=
    offsets_apart valid.state.1 (by decide) (by change 228784+32*136 ≤ 245392; decide)
      (by decide) (by decide)
  refine ⟨prev.1,fun q h => keep q (.inr (.inr (prev.2 q h)))
    (fun st => valid.stackState q ⟨st,prev.2 q h⟩) ?_⟩
  intro k hk hit
  have table := (challenge_table valid).2.1
  have slot : Within (challengeSlot l k) (challengeTable l) :=
    offset_within table (by change k*136+136 ≤ 32*136; omega) (by decide)
  have part : Within (marker l k) (challengeSlot l k) :=
    offset_within slot.1 (by change 64+8 ≤ 136; decide) (by decide)
  exact apart q ⟨h,(part.trans slot).2 q hit⟩

theorem MintSource.preserved (before : MintSource l i m) (valid : l.Valid d)
    (keep : ScanFrame l m n) : MintSource l i n := by
  have scratch := keep.scratch valid
  have room := valid.room
  have state : SameBytes m n ⟨l.state,228784⟩ := by
    simpa only [atOffset,Layout.stateArea,BitVec.add_zero] using keep.before_table valid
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
      ((scratch.slice (off := 152) (len := 12) (by omega)).octet _ k.isLt)
  · refine Eq.trans ?_ before.seed
    funext k
    exact (state.slice (off := 112) (len := 32) (by change 112+32 ≤ 228784; decide)).octet _ k.isLt

end Discv5.OnMessagePacket
