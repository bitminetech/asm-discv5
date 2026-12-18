import ImportedProofs.Discv5OnMessagePacket.MintFrame

namespace Discv5.OnMessagePacket

open Crypto.Baseline (Region Address)
open SendMessage (Layout Within offset_within offsets_apart disjoint_flip)
open SendMessage.Layout (atOffset)

def mintTable (l : Layout) := atOffset l.stateArea 2096 (442*448)

def MintWrite (l : Layout) (j : Nat) (stack : Region) (q : Address) : Prop :=
  stack.Contains q ∨ (challengeSlot l j).Contains q ∨ l.cursor.Contains q

def MintRead (l : Layout) (q : Address) : Prop :=
  l.scratch.Contains q ∨ l.seed.Contains q ∨ (mintTable l).Contains q

structure MintLoans (l : Layout) (j : Nat) (stack : Region) : Prop where
  scratch : l.scratch.base.toNat + 64760 ≤ 2^64
  state : l.state.toNat + 2096 + 442 * 448 ≤ 2^64
  table : l.state + 2096 ≠ 0
  root : (atOffset l.scratch 8 8).Valid
  clock : (atOffset l.scratch 24 8).Valid
  endpoint : (atOffset l.scratch 32 32).Valid
  nonce : (atOffset l.scratch 152 12).Valid
  sender : (atOffset l.scratch 176 32).Valid
  key : l.seed.Valid
  nodes : (mintTable l).Valid
  slot : (challengeSlot l j).Valid
  cursor : l.cursor.Valid
  exclusive : ∀ q, MintWrite l j stack q → l.stack.Contains q ∨ l.stateArea.Contains q
  separate : ∀ q, MintWrite l j stack q → ¬MintRead l q
  stackSlot : stack.Disjoint (challengeSlot l j)
  stackCounter : stack.Disjoint l.cursor
  slotCounter : (challengeSlot l j).Disjoint l.cursor

variable {l : Layout} {d : SendMessage.Input} {j : Nat} {stack : Region}

theorem mint_loans (valid : l.Valid d) (hj : j < 32) (frame : Within stack l.stack) :
    MintLoans l j stack := by
  have room := valid.room
  have scratch : l.scratch.base.toNat + l.scratch.bytes ≤ 2^64 := valid.scratch.1
  have state : l.state.toNat + 245392 ≤ 2^64 := valid.state.1
  have bytes : l.stateArea.bytes = 245392 := rfl
  have key : Within l.seed l.stateArea := offset_within valid.state.1 (by omega) (by decide)
  have cursor : Within l.cursor l.stateArea := offset_within valid.state.1 (by omega) (by decide)
  have nodes : Within (mintTable l) l.stateArea := offset_within valid.state.1 (by omega) (by decide)
  have table := (challenge_table valid).2.1
  have slot : Within (challengeSlot l j) (challengeTable l) :=
    offset_within table (by change j*136+136 ≤ 32*136; omega) (by decide)
  have slotArea := slot.trans (challenge_table valid).1
  have keyCounter : l.seed.Disjoint l.cursor :=
    offsets_apart valid.state.1 (by decide) (by omega) (by decide) (by decide)
  have counterNodes : l.cursor.Disjoint (mintTable l) :=
    offsets_apart valid.state.1 (by decide) (by omega) (by decide) (by decide)
  have keySlot : l.seed.Disjoint (challengeSlot l j) :=
    slot.right (offsets_apart valid.state.1 (by decide) (by omega) (by decide) (by decide))
  have nodesSlot : (mintTable l).Disjoint (challengeSlot l j) :=
    slot.right (offsets_apart valid.state.1 (by decide) (by omega) (by decide) (by decide))
  have counterSlot : l.cursor.Disjoint (challengeSlot l j) :=
    slot.right (offsets_apart valid.state.1 (by decide) (by omega) (by decide) (by decide))
  have access : ∀ q, MintWrite l j stack q → l.stack.Contains q ∨ l.stateArea.Contains q := by
    rintro q (st|cell|ct)
    · exact .inl (frame.2 _ st)
    · exact .inr (slotArea.2 _ cell)
    · exact .inr (cursor.2 _ ct)
  have nonzero : l.state + 2096 ≠ 0 := by
    have eq := SendMessage.offset_nat valid.state.1 (off := 2096) (n := 442*448)
      (by omega) (by decide)
    change (l.state + 2096).toNat = l.state.toNat + 2096 at eq
    intro h
    rw [h] at eq
    change 0 = _ at eq
    omega
  refine ⟨by omega,by omega,nonzero,
    (offset_within valid.scratch.1 (off := 8) (n := 8) (by omega) (by decide)).1,
    (offset_within valid.scratch.1 (off := 24) (n := 8) (by omega) (by decide)).1,
    (offset_within valid.scratch.1 (off := 32) (n := 32) (by omega) (by decide)).1,
    (offset_within valid.scratch.1 (off := 152) (n := 12) (by omega) (by decide)).1,
    (offset_within valid.scratch.1 (off := 176) (n := 32) (by omega) (by decide)).1,
    key.1,nodes.1,slot.1,cursor.1,access,?_,
    frame.left (slotArea.right valid.stackState),frame.left (cursor.right valid.stackState),
    disjoint_flip counterSlot⟩
  intro q write read
  rcases read with work|seed|node
  · rcases access q write with st|area
    · exact valid.stackScratch q ⟨st,work⟩
    · exact valid.stateScratch q ⟨area,work⟩
  · rcases write with st|cell|ct
    · exact valid.stackState q ⟨frame.2 _ st,key.2 _ seed⟩
    · exact keySlot q ⟨seed,cell⟩
    · exact keyCounter q ⟨seed,ct⟩
  · rcases write with st|cell|ct
    · exact valid.stackState q ⟨frame.2 _ st,nodes.2 _ node⟩
    · exact nodesSlot q ⟨node,cell⟩
    · exact counterNodes q ⟨ct,node⟩

theorem mint_read (valid : l.Valid d) {q : Address} {off len : Nat}
    (room : off + len ≤ 64760) (pos : 0 < len)
    (hit : (atOffset l.scratch off len).Contains q) : MintRead l q := by
  have := valid.room
  exact .inl ((offset_within valid.scratch.1 (off := off) (n := len) (by omega) pos).2 q hit)

end Discv5.OnMessagePacket
