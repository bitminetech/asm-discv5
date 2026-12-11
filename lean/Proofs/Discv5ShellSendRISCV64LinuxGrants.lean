import Proofs.Discv5ShellSendRISCV64LinuxStep

namespace Discv5.ShellSend.RISCV64.Linux

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link)

theorem frameAligned {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial : Machine} (entry : Entry place table socket action initial) :
    (frame initial).base.toNat % 8 = 0 := by
  change (sp initial - 192#64).toNat % 8 = 0
  have lower : 192#64 ≤ sp initial := entry.stackLower
  have aligned := entry.stackAlignment
  rw [BitVec.toNat_sub_of_le lower]
  change ((sp initial).toNat - 192) % 8 = 0
  omega

theorem wordAligned {region : Region} {offset : Nat} (valid : region.Valid)
    (fits : offset + 8 ≤ region.size) (baseAligned : region.base.toNat % 8 = 0)
    (offsetAligned : offset % 8 = 0) :
    (region.base + BitVec.ofNat 64 offset).toNat % 8 = 0 := by
  have bounds : region.base.toNat + region.size ≤ 2 ^ 64 := valid
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show offset < 2^64 by omega),
    Nat.mod_eq_of_lt (show region.base.toNat + offset < 2^64 by omega)]
  omega

theorem wordSpan {region : Region} (valid : region.Valid) {offset : Nat}
    (fits : offset + 8 ≤ region.size) :
    Span region (region.base + BitVec.ofNat 64 offset) 8 := region_span valid fits

theorem readWordGrant {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial : Machine} (entry : Entry place table socket action initial)
    {region : Region} (member : region ∈ [frame initial, context initial, actionStorage initial action])
    (aligned : region.base.toNat % 8 = 0) {offset : Nat} (offsetAligned : offset % 8 = 0)
    (fits : offset + 8 ≤ region.size) :
    LoadGranted initial action (some (region.base + BitVec.ofNat 64 offset)) := by
  have valid : region.Valid := by
    apply entry.valid
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> simp [scratch, immutable]
  intro address atAddress
  cases Option.some.inj atAddress
  exact ⟨wordAligned valid fits aligned offsetAligned, fun i hi =>
    ⟨region, member, wordSpan valid fits i hi⟩⟩

theorem writeWordGrant {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial : Machine} (entry : Entry place table socket action initial)
    {region : Region} (member : region ∈ scratch initial)
    (aligned : region.base.toNat % 8 = 0) {offset : Nat} (offsetAligned : offset % 8 = 0)
    (fits : offset + 8 ≤ region.size) :
    StoreGranted initial (some (region.base + BitVec.ofNat 64 offset)) := by
  have valid : region.Valid := entry.valid _ (List.mem_append_left _ member)
  intro address atAddress
  cases Option.some.inj atAddress
  exact ⟨wordAligned valid fits aligned offsetAligned, fun i hi =>
    ⟨region, member, wordSpan valid fits i hi⟩⟩

theorem frameLoadGrant {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial : Machine} (entry : Entry place table socket action initial)
    {offset : Nat} (aligned : offset % 8 = 0) (fits : offset + 8 ≤ 192) :
    LoadGranted initial action (some ((frame initial).base + BitVec.ofNat 64 offset)) :=
  readWordGrant entry (by simp) (frameAligned entry) aligned fits

theorem frameStoreGrant {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial : Machine} (entry : Entry place table socket action initial)
    {offset : Nat} (aligned : offset % 8 = 0) (fits : offset + 8 ≤ 192) :
    StoreGranted initial (some ((frame initial).base + BitVec.ofNat 64 offset)) :=
  writeWordGrant entry (by simp [scratch]) (frameAligned entry) aligned fits

theorem eventStoreGrant {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial : Machine} (entry : Entry place table socket action initial)
    {offset : Nat} (aligned : offset % 8 = 0) (fits : offset + 8 ≤ 24) :
    StoreGranted initial (some ((eventStorage initial).base + BitVec.ofNat 64 offset)) :=
  writeWordGrant entry (by simp [scratch]) (entry.loanAlignment _ (by simp)) aligned fits

theorem codeEven (base : Address) (aligned : base.toNat % 4 = 0) (offset : Nat)
    (even : offset % 2 = 0) :
    Sail.BitVec.access (base + BitVec.ofNat 64 offset) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

def EvenRelative : Local → Prop
  | .equal _ _ _ imm | .atLeast _ _ imm => (imm.signExtend 64).getLsbD 0 = false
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
  case jump => exact evenAdd _ _ currentEven even
  case returnToLink => exact False.elim even
  all_goals exact nextEven

theorem targetEven (base : Address) (aligned : base.toNat % 4 = 0)
    (slot : Slot) (regs : Registers)
    (returns : slot = 49 → Sail.BitVec.access (regs .ra) 0 = 0#1) :
    Sail.BitVec.access (nextPC base slot regs) 0 = 0#1 := by
  by_cases stop : slot = 49
  · subst slot
    exact returns rfl
  · apply evenSucc ((by decide +kernel : ∀ slot : Slot, slot ≠ 49 → EvenRelative (operation slot)) slot stop)
    · exact codeEven base aligned _ (siteGeometry (slotListed slot)).2.2.1
    · unfold fallthroughPC sitePC
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      apply codeEven base aligned
      exact (by decide +kernel : ∀ slot : Slot,
        ((siteAt slot).offset + (siteAt slot).encoding.width) % 2 = 0) slot

end Discv5.ShellSend.RISCV64.Linux
