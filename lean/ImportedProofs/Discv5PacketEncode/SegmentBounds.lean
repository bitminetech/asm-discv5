import ImportedProofs.Discv5PacketEncode.Segments

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

set_option maxRecDepth 32000
set_option maxHeartbeats 2600000

open Crypto.Baseline (Address Region)

namespace Segment

def Inside (small large : Region) : Prop :=
  small.Valid ∧ ∀ a, small.Contains a → large.Contains a

theorem slice {owner : Region} {off count : Nat} (valid : owner.Valid)
    (room : off + count ≤ owner.bytes) :
    Inside ⟨owner.base + BitVec.ofNat 64 off,count⟩ owner := by
  have base := owner.base.isLt
  unfold Region.Valid at valid
  by_cases empty : count = 0
  · subst count
    constructor
    · change (owner.base + BitVec.ofNat 64 off).toNat + 0 ≤ 2^64
      have := (owner.base + BitVec.ofNat 64 off).isLt
      omega
    · intro a ha
      simp only [Region.Contains,Nat.add_zero] at ha
      omega
  have position : (owner.base + BitVec.ofNat 64 off).toNat = owner.base.toNat + off := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  constructor
  · simp only [Region.Valid,position]
    omega
  · intro a hit
    simp only [Region.Contains,position] at hit ⊢
    omega

def inputOwner (l : Layout) (f : Frame) : Segment → Region
  | .plain => l.header
  | .masked => f.masked
  | .sealedBody => f.ciphertext

def outputOwner (l : Layout) (f : Frame) : Segment → Region
  | .plain => f.plain
  | .masked | .sealedBody => l.packet

structure Loan (l : Layout) (f : Frame) (i : Input) (a : Authdata) (k : Segment) : Prop where
  source : Inside ⟨k.src l f,(k.count i a).toNat⟩ (k.inputOwner l f)
  target : Inside ⟨k.dst l f i a,(k.count i a).toNat⟩ (k.outputOwner l f)
  apart : Region.Disjoint ⟨k.src l f,(k.count i a).toNat⟩ ⟨k.dst l f i a,(k.count i a).toNat⟩

variable {l : Layout} {f : Frame} {i : Input} {a : Authdata}

theorem loan (valid : l.Valid i) (stack : f.Valid)
    (headerAway : f.stack.Disjoint l.header) (wireAway : f.stack.Disjoint l.packet)
    (sizes : Buffers l i a) (k : Segment) : Loan l f i a k := by
  have short := sizes.shortBound
  have wire := sizes.wireBound
  have clearLength := sizes.clearLen
  have maskLength := sizes.equalLen
  have bodyLength := sizes.wireLen
  have enough : (resultBytes i a).size ≤ l.packet.bytes - 24 := sizes.wire.2.2.2
  have min : 24 ≤ l.packet.bytes := sizes.wire.2.2.1
  have plainArea : f.plain.Valid ∧ (∀ p, f.plain.Contains p → f.stack.Contains p) :=
    (stack.area_address 2).2
  have maskArea : f.masked.Valid ∧ (∀ p, f.masked.Contains p → f.stack.Contains p) :=
    (stack.area_address 3).2
  have cipherArea : f.ciphertext.Valid ∧ (∀ p, f.ciphertext.Contains p → f.stack.Contains p) :=
    (stack.area_address 4).2
  have inputs : Inside ⟨k.src l f,(k.count i a).toNat⟩ (k.inputOwner l f) := by
    rw [(counts sizes).2.2]
    cases k with
    | plain =>
      exact slice (off := 568) valid.header.1
        (by change 568 + (plainHeader i a).size ≤ 1064; omega)
    | masked =>
      exact slice (off := 24) maskArea.1
        (by change 24 + (maskedHeader i a).size ≤ 520; omega)
    | sealedBody =>
      exact slice (off := 24) cipherArea.1
        (by change 24 + (payload i a).size ≤ 1304; omega)
  have outputs : Inside ⟨k.dst l f i a,(k.count i a).toNat⟩ (k.outputOwner l f) := by
    rw [(counts sizes).2.2]
    cases k with
    | plain =>
      exact slice (off := 24) plainArea.1
        (by change 24 + (plainHeader i a).size ≤ 520; omega)
    | masked =>
      exact slice (off := 40) valid.packet.1
        (by change 40 + (maskedHeader i a).size ≤ l.packet.bytes; omega)
    | sealedBody =>
      have h := slice (off := 24 + (clear i a).size) (count := (payload i a).size)
        valid.packet.1 (by omega)
      rw [BitVec.ofNat_add,← BitVec.add_assoc] at h
      exact h
  refine ⟨inputs,outputs,?_⟩
  rintro p ⟨srcHit,dstHit⟩
  have x := inputs.2 p srcHit
  have y := outputs.2 p dstHit
  cases k with
  | plain => exact headerAway p ⟨plainArea.2 p y,x⟩
  | masked => exact wireAway p ⟨maskArea.2 p x,y⟩
  | sealedBody => exact wireAway p ⟨cipherArea.2 p x,y⟩

end Segment

end Discv5.PacketEncode
