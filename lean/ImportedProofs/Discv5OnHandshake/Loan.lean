import ImportedProofs.Discv5OnHandshake.Ports
import ImportedProofs.Discv5OnMessagePacket.Align
import Proofs.Discv5DeriveKeysInputs

namespace Discv5.OnHandshake

open SendMessage (Layout Within offset_aligned offset_within offsets_apart disjoint_flip)
open SendMessage.Layout (atOffset)
open PacketEncode.Layout (WellLocated)
open OnMessagePacket (challengeSlot)
open Crypto.Baseline (Region)
open DeriveKeys (Buffers)

/-- The handshake uses the selected challenge's data, the local private
    key and the ephemeral key from the header. No received length is used
    to justify a readable extent. -/
def keyBuffers (l : Layout) (j : Nat) : Buffers :=
  ⟨l.state,l.scratch.base + 296,(challengeSlot l j).base + 72,
    l.scratch.base + 11024,l.scratch.base + 13064⟩

variable {l : Layout} {d : SendMessage.Input} {j : Nat}

theorem challenge_data (l : Layout) (j : Nat) :
    (keyBuffers l j).salt = atOffset l.stateArea (228784 + j*136 + 72) 63 := by
  simp only [keyBuffers,Buffers.salt,challengeSlot,OnMessagePacket.challengeTable,atOffset,
    Layout.stateArea,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

structure KeyLoan (l : Layout) (b : Buffers) : Prop where
  privateKey : Within b.privateKey l.stateArea
  publicKey : Within b.publicKey l.scratch
  salt : Within b.salt l.stateArea
  parties : Within b.parties l.scratch
  output : Within b.output l.scratch
  alignment : b.scalar.toNat % 8 = 0 ∧ b.peer.toNat % 8 = 0 ∧ b.challenge.toNat % 8 = 0 ∧
    b.ids.toNat % 8 = 0 ∧ b.keys.toNat % 8 = 0
  peer : b.publicKey.Disjoint b.output
  ids : b.parties.Disjoint b.output

theorem key_loan (v : l.Valid d) (bound : j < 32) : KeyLoan l (keyBuffers l j) := by
  have room := v.room
  have privatePart : Within (keyBuffers l j).privateKey l.stateArea := by
    have sub := offset_within (off := 0) (n := 32) v.state.1 (by change 0 + 32 ≤ 245392; decide) (by decide)
    simpa only [atOffset,Layout.stateArea,show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero,keyBuffers,
      Buffers.privateKey] using sub
  have peer : WellLocated (atOffset l.scratch 296 33) :=
    offset_aligned v.scratch (by omega) (by decide) (by decide)
  have ids : WellLocated (atOffset l.scratch 11024 64) :=
    offset_aligned v.scratch (by omega) (by decide) (by decide)
  have out : WellLocated (atOffset l.scratch 13064 32) :=
    offset_aligned v.scratch (by omega) (by decide) (by decide)
  have challenge : WellLocated (keyBuffers l j).salt := by
    rw [challenge_data]
    exact offset_aligned v.state (by change 228784 + j*136 + 72 + 63 ≤ 245392; omega)
      (by decide) (by omega)
  refine ⟨privatePart,?_,?_,?_,?_,⟨v.state.2,peer.2,challenge.2,ids.2,out.2⟩,?_,?_⟩
  · exact offset_within (off := 296) (n := 33) v.scratch.1 (by omega) (by decide)
  · rw [challenge_data]
    exact offset_within v.state.1 (by change 228784 + j*136 + 72 + 63 ≤ 245392; omega) (by decide)
  · exact offset_within (off := 11024) (n := 64) v.scratch.1 (by omega) (by decide)
  · exact offset_within (off := 13064) (n := 32) v.scratch.1 (by omega) (by decide)
  · exact offsets_apart (off := 296) (n := 33) (other := 13064) (size := 32)
      v.scratch.1 (by decide) (by omega) (by decide) (by decide)
  · exact offsets_apart (off := 11024) (n := 64) (other := 13064) (size := 32)
      v.scratch.1 (by decide) (by omega) (by decide) (by decide)

theorem KeyLoan.valid {b : Buffers} {stack : Region} (h : KeyLoan l b)
    (v : l.Valid d) (reserved : Within stack l.stack) : b.Valid stack := by
  refine ⟨h.privateKey.1,h.publicKey.1,h.salt.1,h.parties.1,h.output.1,h.alignment,?_,
    reserved.left (h.output.right v.stackScratch)⟩
  rintro a (st|keys) (priv|peer|salt|ids)
  · exact v.stackState a ⟨reserved.2 _ st,h.privateKey.2 _ priv⟩
  · exact v.stackScratch a ⟨reserved.2 _ st,h.publicKey.2 _ peer⟩
  · exact v.stackState a ⟨reserved.2 _ st,h.salt.2 _ salt⟩
  · exact v.stackScratch a ⟨reserved.2 _ st,h.parties.2 _ ids⟩
  · exact v.stateScratch a ⟨h.privateKey.2 _ priv,h.output.2 _ keys⟩
  · exact h.peer a ⟨peer,keys⟩
  · exact v.stateScratch a ⟨h.salt.2 _ salt,h.output.2 _ keys⟩
  · exact h.ids a ⟨ids,keys⟩

end Discv5.OnHandshake
