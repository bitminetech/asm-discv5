import Proofs.Discv5ShellReceiveRISCV64LinuxRecvErr

namespace Discv5.ShellReceive.RISCV64.Linux

open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ENREndpoint.RISCV64 (writeRAM)
open Discv5.ShellSockaddr.RISCV64.Linux (writeRAM_outside)

def eventAddress (initial : Machine) (offset : Nat) : Address :=
  (eventStorage initial).base + BitVec.ofNat 64 offset

theorem eventSpan {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {owner : Machine} (entry : Entry place table socket deadline owner)
    {offset width : Nat} (fits : offset + width ≤ eventCapacity) :
    Span (eventStorage owner) (eventAddress owner offset) width :=
  region_span (entry.valid _ (by simp [writableRegions])) fits

theorem eventStoreGrant {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {owner : Machine} (entry : Entry place table socket deadline owner)
    {offset width : Nat} (supported : width = 1 ∨ width = 8)
    (aligned : offset % width = 0) (fits : offset + width ≤ eventCapacity) :
    StoreGranted owner (some (eventAddress owner offset, width)) := by
  refine writeGrant entry (by simp [writableRegions]) ?_ ?_ aligned fits
  · rcases supported with rfl | rfl <;> decide
  · have a := entry.loanAlignment (eventStorage owner) (by simp)
    rcases supported with rfl | rfl <;> omega

theorem eventStoreOutside {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {owner before after : Machine} (entry : Entry place table socket deadline owner)
    {offset width : Nat} (supported : width = 1 ∨ width = 8)
    (aligned : offset % width = 0) (fits : offset + width ≤ eventCapacity)
    {bytes : BitVec (8 * width)}
    (memory : after.mem = (writeRAM before (place.backing (eventAddress owner offset)) width bytes).mem) :
    Outside place (InSpan (eventAddress owner offset) width) before.mem after.mem := by
  intro physical forbidden
  rw [memory]
  apply writeRAM_outside
  intro i hi alias
  have grant := eventStoreGrant entry supported aligned fits (eventAddress owner offset) width rfl
  have contiguous := entry.contiguous (eventAddress owner offset) width
    (by rcases supported with rfl | rfl <;> simp) (.inr (.inr ⟨grant.1, fun j hj =>
      ⟨eventStorage owner, by simp [writableRegions], eventSpan entry fits j hj⟩⟩))
  exact forbidden _ ⟨i, hi, rfl⟩ ((contiguous i hi).trans alias.symm)

theorem SavedFrame.storeEvent {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {owner before after : Machine} (entry : Entry place table socket deadline owner)
    {original : Registers} (old : SavedFrame place owner before original) {offset width : Nat}
    (supported : width = 1 ∨ width = 8) (aligned : offset % width = 0)
    (fits : offset + width ≤ eventCapacity) {bytes : BitVec (8 * width)}
    (memory : after.mem = (writeRAM before (place.backing (eventAddress owner offset)) width bytes).mem) :
    SavedFrame place owner after original := by
  intro i
  apply (old i).transfer
  intro j hj
  apply eventStoreOutside entry supported aligned fits memory
  rintro addr ⟨k, hk, rfl⟩ alias
  have stack := frameSpan entry (offset := 16 + 8 * i.val) (width := 8)
    (by have less := i.isLt; omega) j hj
  have event := eventSpan entry fits k hk
  exact entry.scratchAliases _ _ ⟨eventStorage owner, by simp [writableRegions], event⟩
    ⟨frame owner, by simp [writableRegions], stack⟩ (fun same => entry.distinctScratch _ stack (same ▸ event)) alias

theorem eventOffsetsDistinct {base : Address} {left right wl wr : Nat}
    (leftFits : left + wl ≤ eventCapacity) (rightFits : right + wr ≤ eventCapacity)
    (separate : left + wl ≤ right ∨ right + wr ≤ left) {i j : Nat} (il : i < wl) (jr : j < wr) :
    base + BitVec.ofNat 64 left + BitVec.ofNat 64 i ≠
    base + BitVec.ofNat 64 right + BitVec.ofNat 64 j := by
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  intro same
  have n := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp same)
  have cap : eventCapacity = 1336 := rfl
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show left + i < 2^64 by omega),
    Nat.mod_eq_of_lt (show right + j < 2^64 by omega)] at n
  omega

theorem eventUnchanged {place : Placement} {table : DescriptorTable} {socket : Socket}
    {deadline : UInt64} {owner before after : Machine} (entry : Entry place table socket deadline owner)
    {left right wl wr : Nat} (supported : wr = 1 ∨ wr = 8) (aligned : right % wr = 0)
    (leftFits : left + wl ≤ eventCapacity) (rightFits : right + wr ≤ eventCapacity)
    (separate : left + wl ≤ right ∨ right + wr ≤ left) {bytes : BitVec (8 * wr)}
    (memory : after.mem = (writeRAM before (place.backing (eventAddress owner right)) wr bytes).mem) :
    ∀ i < wl, after.mem[(place.backing (eventAddress owner left + BitVec.ofNat 64 i)).toNat]? =
      before.mem[(place.backing (eventAddress owner left + BitVec.ofNat 64 i)).toNat]? := by
  intro i hi
  apply eventStoreOutside entry supported aligned rightFits memory
  rintro a ⟨j, hj, rfl⟩ alias
  exact entry.scratchAliases _ _
    ⟨eventStorage owner, by simp [writableRegions], eventSpan entry rightFits j hj⟩
    ⟨eventStorage owner, by simp [writableRegions], eventSpan entry leftFits i hi⟩
    (Ne.symm (eventOffsetsDistinct leftFits rightFits separate hi hj)) alias

theorem eventOffset {initial : Machine} (a b : Nat) :
    eventAddress initial a + BitVec.ofNat 64 b = eventAddress initial (a + b) := by
  unfold eventAddress
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

end Discv5.ShellReceive.RISCV64.Linux
