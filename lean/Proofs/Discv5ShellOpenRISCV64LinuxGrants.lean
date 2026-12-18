import Proofs.Discv5ShellOpenRISCV64LinuxStep

namespace Discv5.ShellOpen.RISCV64.Linux

open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellReceive.RISCV64.Linux (Placement memoryView inRegions readGPR accesses operands
  RAM complete storePartial endpointPlacement EndpointObservation executeScalar prepare retire GPR Registers update agrees)
open Discv5.ShellReceive.RISCV64.Linux (Local StoreWidth ordinaryInstruction ArithmeticReady
  agreesNext agreesPC agreesWrite)

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link)

theorem frameAligned {place : Placement} {ep : UDPEndpoint} {initial : Machine} (entry : Entry place ep initial) :
    (frame initial).base.toNat % 16 = 0 := by
  change (sp initial - 208#64).toNat % 16 = 0
  have lower : 208#64 ≤ sp initial := entry.stackLower
  have aligned := entry.stackAlignment
  rw [BitVec.toNat_sub_of_le lower]
  change ((sp initial).toNat - 208) % 16 = 0
  omega

theorem readRegionValid {place : Placement} {ep : UDPEndpoint} {initial : Machine} (entry : Entry place ep initial)
    {region : Region} (member : region ∈ readableRegions initial) : region.Valid := by
  apply entry.valid
  simp only [readableRegions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> simp [writableRegions, stableRegions]

theorem alignedOffset {region : Region} {offset width : Nat} (valid : region.Valid)
    (positive : 0 < width) (fits : offset + width ≤ region.size)
    (baseAligned : region.base.toNat % width = 0) (offsetAligned : offset % width = 0) :
    (region.base + BitVec.ofNat 64 offset).toNat % width = 0 := by
  have bounds : region.base.toNat + region.size ≤ 2 ^ 64 := valid
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show offset < 2^64 by omega),
    Nat.mod_eq_of_lt (show region.base.toNat + offset < 2^64 by omega), Nat.add_mod]
  simp [baseAligned, offsetAligned]

theorem readWordGrant {place : Placement} {ep : UDPEndpoint} {initial : Machine} (entry : Entry place ep initial)
    {region : Region} (member : region ∈ readableRegions initial)
    (aligned : region.base.toNat % 8 = 0) {offset : Nat} (offsetAligned : offset % 8 = 0)
    (fits : offset + 8 ≤ region.size) :
    LoadGranted initial (some (region.base + BitVec.ofNat 64 offset)) := by
  have valid := readRegionValid entry member
  intro address atAddress
  cases Option.some.inj atAddress
  exact ⟨alignedOffset valid (by decide) fits aligned offsetAligned,
    fun i hi => ⟨region, member, region_span valid fits i hi⟩⟩

theorem writeGrant {place : Placement} {ep : UDPEndpoint} {initial : Machine} (entry : Entry place ep initial)
    {region : Region} (member : region ∈ writableRegions initial) {width : Nat}
    (positive : 0 < width) (aligned : region.base.toNat % width = 0)
    {offset : Nat} (offsetAligned : offset % width = 0) (fits : offset + width ≤ region.size) :
    StoreGranted initial (some (region.base + BitVec.ofNat 64 offset, width)) := by
  have valid : region.Valid := entry.valid _ (List.mem_append_left _ member)
  intro address size atAddress
  cases Option.some.inj atAddress
  exact ⟨alignedOffset valid positive fits aligned offsetAligned,
    fun i hi => ⟨region, member, region_span valid fits i hi⟩⟩

theorem frameStoreGrant {place : Placement} {ep : UDPEndpoint} {initial : Machine} (entry : Entry place ep initial)
    {offset width : Nat} (widthOK : width = 1 ∨ width = 4 ∨ width = 8)
    (aligned : offset % width = 0) (fits : offset + width ≤ 208) :
    StoreGranted initial (some ((frame initial).base + BitVec.ofNat 64 offset, width)) := by
  refine writeGrant entry (by simp [writableRegions]) ?_ ?_ aligned fits
  · rcases widthOK with rfl | rfl | rfl <;> decide
  · have baseAligned := frameAligned entry
    rcases widthOK with rfl | rfl | rfl <;> omega

theorem frameLoadGrant {place : Placement} {ep : UDPEndpoint} {initial : Machine} (entry : Entry place ep initial)
    {offset : Nat} (aligned : offset % 8 = 0) (fits : offset + 8 ≤ 208) :
    LoadGranted initial (some ((frame initial).base + BitVec.ofNat 64 offset)) := by
  refine readWordGrant entry (by simp [readableRegions]) ?_ aligned fits
  have baseAligned := frameAligned entry
  omega

theorem codeEven (base : Address) (aligned : base.toNat % 4 = 0) (offset : Nat)
    (even : offset % 2 = 0) :
    Sail.BitVec.access (base + BitVec.ofNat 64 offset) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

def EvenRelative : Local → Prop
  | .equal _ _ _ imm | .atLeast _ _ imm | .below _ _ imm => (imm.signExtend 64).getLsbD 0 = false
  | .jump _ imm => (imm.signExtend 64).getLsbD 0 = false
  | .returnToLink => False
  | _ => True

private instance (op : Local) : Decidable (EvenRelative op) := by
  cases op <;> unfold EvenRelative <;> infer_instance

private theorem evenAdd (a offset : BitVec 64)
    (aEven : Sail.BitVec.access a 0 = 0#1) (offEven : offset.getLsbD 0 = false) :
    Sail.BitVec.access (a + offset) 0 = 0#1 := by
  change BitVec.ofBool (a.getLsbD 0) = 0#1 at aEven
  have low : a.getLsbD 0 = false := by
    cases h : a.getLsbD 0
    · rfl
    · rw [h] at aEven
      cases aEven
  have aMod : a.toNat % 2 = 0 := Nat.mod_two_eq_zero_iff_testBit_zero.mpr low
  have offMod : offset.toNat % 2 = 0 := Nat.mod_two_eq_zero_iff_testBit_zero.mpr offEven
  apply halfword_aligned_of_toNat
  rw [BitVec.toNat_add]
  omega

private theorem evenSucc {op : Local} (even : EvenRelative op)
    (registers : Registers) (inPC next : Address)
    (currentEven : Sail.BitVec.access inPC 0 = 0#1)
    (nextEven : Sail.BitVec.access next 0 = 0#1) :
    Sail.BitVec.access (op.target registers inPC next) 0 = 0#1 := by
  cases op <;> simp only [Local.target]
  case equal =>
    split
    · exact evenAdd _ _ currentEven even
    · exact nextEven
  case atLeast =>
    split
    · exact evenAdd _ _ currentEven even
    · exact nextEven
  case below =>
    split
    · exact evenAdd _ _ currentEven even
    · exact nextEven
  case jump => exact evenAdd _ _ currentEven even
  case returnToLink => exact False.elim even
  all_goals exact nextEven

theorem targetEven (base : Address) (aligned : base.toNat % 4 = 0)
    (slot : Slot) (regs : Registers)
    (returns : slot = 96 → Sail.BitVec.access (regs .ra) 0 = 0#1) :
    Sail.BitVec.access (nextPC base slot regs) 0 = 0#1 := by
  by_cases stop : slot = 96
  · subst slot
    exact returns rfl
  · apply evenSucc ((by decide +kernel : ∀ slot : Slot, slot ≠ 96 → EvenRelative (operation slot)) slot stop)
    · exact codeEven base aligned _ (siteGeometry (slotListed slot)).2.2.1
    · unfold fallthroughPC sitePC
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      apply codeEven base aligned
      exact (by decide +kernel : ∀ slot : Slot,
        ((siteAt slot).offset + (siteAt slot).encoding.width) % 2 = 0) slot

end Discv5.ShellOpen.RISCV64.Linux
