import ImportedProofs.Discv5SendMessage.Queue

namespace Discv5.SendMessage.Layout
open Crypto.Baseline (Region Address)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def WordIn (r : Region) (a : Address) : Prop :=
  ∀ k < 8, r.Contains (a + BitVec.ofNat 64 k)

theorem word_offset {r : Region} {off : Nat} (valid : r.Valid) (room : off+8 ≤ r.bytes) :
    WordIn r (r.base+BitVec.ofNat 64 off) := by
  intro k hk
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by omega)

variable {l : Layout} {i : Input} (v : l.Valid i)
include v

theorem child_stack {depth : Nat} (fits : depth ≤ l.frame.depth) :
    Within ⟨l.childSP-BitVec.ofNat 64 depth,depth⟩ l.stack := by
  apply Within.trans _ (frame_stack v)
  have low := (frame_valid v).low_address
  change l.frame.low.toNat + l.frame.depth = l.childSP.toNat at low
  have bound := l.childSP.isLt
  have begin : (l.childSP-BitVec.ofNat 64 depth).toNat = l.childSP.toNat-depth := by
    rw [BitVec.toNat_sub_of_le]
    · rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    · rw [BitVec.le_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
  constructor
  · change (l.childSP-BitVec.ofNat 64 depth).toNat + depth ≤ 2^64
    omega
  · intro a inside
    simp only [Region.Contains,PacketEncode.Frame.stack] at inside ⊢
    omega

theorem encoder_words (hit : Option Nat) (count : Word) :
    let e := l.encoder hit count
    WordIn l.scratch (e.head+32#64) ∧
    WordIn l.scratch (e.message.base+16#64) ∧
    WordIn l.scratch e.packet.base := by
  have room := v.room
  dsimp only [encoder,header,plaintext,output,probeData,atOffset]
  refine ⟨?_,?_,word_offset v.scratch.1 (by omega)⟩
  · rw [BitVec.add_assoc]
    exact word_offset (off := 1232) v.scratch.1 (by omega)
  · cases hit
    · change WordIn l.scratch (l.scratch.base + 13096#64 + 16#64)
      rw [BitVec.add_assoc]
      exact word_offset (off := 13112) v.scratch.1 (by omega)
    · change WordIn l.scratch (l.scratch.base + 5472#64 + 16#64)
      rw [BitVec.add_assoc]
      exact word_offset (off := 5488) v.scratch.1 (by omega)

theorem scratch_away {depth : Nat} (fits : depth ≤ l.frame.depth)
    {addr : Address} (read : WordIn l.scratch addr) :
    ∀ k < 8, ¬(Region.mk (l.childSP-BitVec.ofNat 64 depth) depth).Contains
      (addr+BitVec.ofNat 64 k) :=
  fun k fit member => v.stackScratch _ ⟨(child_stack v fits).2 _ member,read k fit⟩

end Discv5.SendMessage.Layout
