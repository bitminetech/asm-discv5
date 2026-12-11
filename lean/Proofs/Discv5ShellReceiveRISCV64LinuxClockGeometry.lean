import Proofs.Discv5ShellReceiveRISCV64LinuxRun

namespace Discv5.ShellReceive.RISCV64.Linux

set_option maxRecDepth 4000

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link)

local notation "Clock" => Discv5.ShellNow.LinuxRISCV64.Entry

def wrapperStack (initial : Machine) : Address := sp initial - 224

def inClockLoan (initial : Machine) (a : Address) : Prop :=
  (Discv5.ShellNow.LinuxRISCV64.timespec (wrapperStack initial)).Contains a

theorem clockStackBase (initial : Machine) :
    (Discv5.ShellNow.LinuxRISCV64.timespec (wrapperStack initial)).base =
      (frame initial).base := by
  change (sp initial - 224#64) - 16#64 = sp initial - 240#64
  let stack := sp initial
  change (stack - 224#64) - 16#64 = stack - 240#64
  calc
    (stack - 224#64) - 16#64 = (stack - 224#64) + (-16#64) := BitVec.sub_eq_add_neg _ _
    _ = (stack + (-224#64)) + (-16#64) :=
      congrArg (fun value : BitVec 64 => value + (-16#64)) (BitVec.sub_eq_add_neg _ _)
    _ = stack + ((-224#64) + (-16#64)) := BitVec.add_assoc _ _ _
    _ = stack + (-240#64) := congrArg (fun value : BitVec 64 => stack + value) (by decide +kernel)
    _ = stack - 240#64 := (BitVec.sub_eq_add_neg _ _).symm

theorem clockLoanInFrame {initial : Machine} {a : Address}
    (owned : inClockLoan initial a) : (frame initial).Contains a := by
  change (Discv5.ShellNow.LinuxRISCV64.timespec (wrapperStack initial)).Contains a at owned
  unfold Region.Contains at *
  rw [clockStackBase] at owned
  change _ ∧ a.toNat < (frame initial).base.toNat + 16 at owned
  change _ ∧ a.toNat < (frame initial).base.toNat + 240
  omega

theorem clockLoanValid {place : Placement} {table : DescriptorTable} {socket : Socket} {deadline : UInt64}
    {initial : Machine} (entry : Entry place table socket deadline initial) :
    (Discv5.ShellNow.LinuxRISCV64.timespec (wrapperStack initial)).Valid := by
  have frameValid := entry.valid (frame initial) (by simp [writableRegions])
  unfold Region.Valid at *
  rw [clockStackBase]
  change _ + 240 ≤ _ at frameValid
  change (frame initial).base.toNat + 16 ≤ 2^64
  omega

theorem wrapperStackProperties {place : Placement} {table : DescriptorTable} {socket : Socket} {deadline : UInt64}
    {initial : Machine} (entry : Entry place table socket deadline initial) :
    16 ≤ (wrapperStack initial).toNat ∧ (wrapperStack initial).toNat % 16 = 0 := by
  change 16 ≤ (sp initial - 224#64).toNat ∧ (sp initial - 224#64).toNat % 16 = 0
  have room := entry.stackLower
  have align := entry.stackAlignment
  rw [BitVec.toNat_sub_of_le (show 224#64 ≤ sp initial from Nat.le_trans (by decide) room)]
  change 16 ≤ (sp initial).toNat - 224 ∧ ((sp initial).toNat - 224) % 16 = 0
  omega

theorem clockAligned {place : Placement} {table : DescriptorTable} {socket : Socket} {deadline : UInt64}
    {initial : Machine} (entry : Entry place table socket deadline initial) :
    (clockBase (pc initial)).toNat % 4 = 0 := by
  change (pc initial - 576#64).toNat % 4 = 0
  have room : 576#64 ≤ pc initial := Nat.le_trans (by decide) entry.baseLower
  rw [BitVec.toNat_sub_of_le room]
  have align := entry.codeAlignment
  change ((pc initial).toNat - 576) % 4 = 0
  omega

theorem clockInside {a : Address} {initial : Machine}
    (inside : (clockCode initial).Contains a) : inRegions (executableRegions initial) a :=
  ⟨clockCode initial, by simp [executableRegions], inside⟩

theorem readStackInside {a : Address} {initial : Machine} (inside : inClockLoan initial a) :
    inRegions (readableRegions initial) a :=
  ⟨frame initial, by simp [readableRegions], clockLoanInFrame inside⟩

theorem writeStackInside {a : Address} {initial : Machine} (inside : inClockLoan initial a) :
    inRegions (writableRegions initial) a :=
  ⟨frame initial, by simp [writableRegions], clockLoanInFrame inside⟩

theorem clockReturnGeometry {place : Placement} {table : DescriptorTable} {socket : Socket} {deadline : UInt64}
    {initial : Machine} (entry : Entry place table socket deadline initial)
    {offset : Nat} (within : offset < executableExtent) :
    (code initial).Contains (pc initial + BitVec.ofNat 64 offset) ∧
      ¬(clockCode initial).Contains (pc initial + BitVec.ofNat 64 offset) := by
  have codeValid := entry.valid (code initial) (by simp [stableRegions, executableRegions])
  have inside := offset_in_region codeValid within
  refine ⟨inside, ?_⟩
  intro inClock
  have room : 576#64 ≤ pc initial := Nat.le_trans (by decide) entry.baseLower
  have upper := inClock.2
  have lower := inside.1
  change (pc initial).toNat ≤ (pc initial + BitVec.ofNat 64 offset).toNat at lower
  change (pc initial + BitVec.ofNat 64 offset).toNat < (pc initial - 576#64).toNat + 52 at upper
  rw [BitVec.toNat_sub_of_le room] at upper
  change _ < (pc initial).toNat - 576 + 52 at upper
  have margin := entry.baseLower
  omega

end Discv5.ShellReceive.RISCV64.Linux
