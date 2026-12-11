import Proofs.Discv5ShellReceiveRISCV64LinuxDelay
import Proofs.Discv5ShellReceiveRISCV64LinuxTrap

namespace Discv5.ShellReceive.RISCV64.Linux

open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ENREndpoint.RISCV64 (writeRAM)
open Discv5.ShellSockaddr.RISCV64.Linux (writeRAM_outside)

theorem frameSpan {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {owner : Machine} (entry : Entry place table socket deadline owner)
    {offset width : Nat} (fits : offset + width ≤ 240) :
    Span (frame owner) ((frame owner).base + BitVec.ofNat 64 offset) width :=
  region_span (entry.valid _ (by simp [writableRegions])) fits

theorem frameApart {base : Address} {left right w1 w2 : Nat}
    (leftBound : left + w1 ≤ 240) (rightBound : right + w2 ≤ 240)
    (distinct : left + w1 ≤ right ∨ right + w2 ≤ left) {i j : Nat} (hi : i < w1) (hj : j < w2) :
    base + BitVec.ofNat 64 left + BitVec.ofNat 64 i ≠
      base + BitVec.ofNat 64 right + BitVec.ofNat 64 j := by
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  intro same
  have equal := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp same)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show left + i < 2^64 by omega),
    Nat.mod_eq_of_lt (show right + j < 2^64 by omega)] at equal
  omega

theorem frameStoreSeparate {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {owner before after : Machine} (entry : Entry place table socket deadline owner)
    {left right w1 w2 : Nat} (supported : w2 = 1 ∨ w2 = 4 ∨ w2 = 8)
    (leftBound : left + w1 ≤ 240) (rightBound : right + w2 ≤ 240)
    (distinct : left + w1 ≤ right ∨ right + w2 ≤ left) (aligned : right % w2 = 0)
    {bytes : BitVec (8 * w2)}
    (memory : after.mem = (writeRAM before (place.backing ((frame owner).base + BitVec.ofNat 64 right))
      w2 bytes).mem) :
    ∀ j < w1, after.mem[(place.backing ((frame owner).base + BitVec.ofNat 64 left + BitVec.ofNat 64 j)).toNat]? =
      before.mem[(place.backing ((frame owner).base + BitVec.ofNat 64 left + BitVec.ofNat 64 j)).toNat]? := by
  intro j hj
  rw [memory]
  apply writeRAM_outside
  intro k hk eq
  let p := (frame owner).base + BitVec.ofNat 64 right
  have access := frameStoreGrant entry supported aligned rightBound p w2 rfl
  have cont := entry.contiguous p w2 (by rcases supported with rfl | rfl | rfl <;> simp)
    (.inr (.inr ⟨access.1, fun i hi => by
      obtain ⟨region, member, inside⟩ := access.2 i hi
      exact ⟨region, by simp [member], inside⟩⟩))
  have apart := frameApart (base := (frame owner).base) leftBound rightBound distinct hj hk
  have inside : inRegions (writableRegions owner) _ :=
    ⟨frame owner, by simp [writableRegions], frameSpan entry leftBound j hj⟩
  exact (entry.scratchAliases _ _ inside (access.2 k hk) apart) (eq.trans (cont k hk).symm)

theorem SavedFrame.storeScratch {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {owner before after : Machine} (entry : Entry place table socket deadline owner)
    {original : Registers} (old : SavedFrame place owner before original) {offset width : Nat}
    (supported : width = 1 ∨ width = 4 ∨ width = 8) (higher : 72 ≤ offset)
    (fits : offset + width ≤ 240) (aligned : offset % width = 0)
    {bytes : BitVec (8 * width)}
    (memory : after.mem = (writeRAM before (place.backing ((frame owner).base + BitVec.ofNat 64 offset))
      width bytes).mem) :
    SavedFrame place owner after original := by
  intro i
  have limit := i.isLt
  exact (old i).transfer (frameStoreSeparate entry supported (by omega) fits (.inl (by omega)) aligned memory)

theorem SavedFrame.sameMemory {place : Placement} {owner before after : Machine} {original : Registers}
    (saved : SavedFrame place owner before original) (memory : after.mem = before.mem) :
    SavedFrame place owner after original :=
  fun i => (saved i).sameMemory memory

theorem readFrameLoan {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {owner : Machine} (entry : Entry place table socket deadline owner)
    {offset width : Nat} (fits : offset + width ≤ 240) :
    readLoan place owner ((frame owner).base + BitVec.ofNat 64 offset) width := by
  intro i hi
  have span := frameSpan entry fits i hi
  have loan : inRegions (readableRegions owner) _ := ⟨frame owner, by simp [readableRegions], span⟩
  exact ⟨loan, entry.read _ loan, entry.ordinaryBacking _ ⟨frame owner, by simp [writableRegions], span⟩⟩

theorem writeFrameLoan {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {owner : Machine} (entry : Entry place table socket deadline owner)
    {offset width : Nat} (fits : offset + width ≤ 240) :
    writeLoan place owner ((frame owner).base + BitVec.ofNat 64 offset) width := by
  intro i hi
  have span := frameSpan entry fits i hi
  have loan : inRegions (writableRegions owner) _ := ⟨frame owner, by simp [writableRegions], span⟩
  exact ⟨loan, entry.write _ loan, entry.ordinaryBacking _ ⟨frame owner, by simp [writableRegions], span⟩⟩

end Discv5.ShellReceive.RISCV64.Linux
