import Proofs.Discv5EntrySetARM64Scalar
import Proofs.Discv5EntrySetARM64Store

namespace Discv5.EntrySet.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.MsgField.ARM64 (writeAt)

set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

def updateSlot (s : State) : Address := s.readReg64 (.gpr 19) + 504 + s.readReg64 (.gpr 24) * 96

def positioned (base : Address) (s : State) : State :=
  let a := writeAt s 9 96 (sitePC base 58)
  let b := writeAt a 9 (s.readReg64 (.gpr 24) * 96) (sitePC base 59)
  let c := writeAt b 26 (s.readReg64 (.gpr 19) + 504) (sitePC base 60)
  writeAt c 26 (updateSlot s) (sitePC base 61)

theorem position_slot {initial s : State} (entry : Entry initial)
    (loaded : ImageLoaded initial.pc s.mem) (live : s.status = .Running)
    (pc : s.pc = sitePC initial.pc 57) :
    Replay initial.pc (continuation initial) s ([57,58,59,60].map (marked initial))
      (positioned initial.pc s) := by
  let base := initial.pc
  let a := writeAt s 9 96 (sitePC base 58)
  let b := writeAt a 9 (s.readReg64 (.gpr 24) * 96) (sitePC base 59)
  let c := writeAt b 26 (s.readReg64 (.gpr 19) + 504) (sitePC base 60)
  have one := constant_at (i := 57) (next := 58) entry loaded live pc 9 96 (by decide) rfl
    (site_add _ _ _ _ (by decide))
  have two := multiply_at (s := a) (i := 58) (next := 59) entry loaded live rfl 9 24 9 rfl
    (site_add _ _ _ _ (by decide))
  have three := add_immediate_at (s := b) (i := 59) (next := 60) entry loaded live rfl 26 19 504 rfl
    (site_add _ _ _ _ (by decide))
  have four := add_register_at (s := c) (i := 60) (next := 61) entry loaded live rfl 26 26 9 rfl
    (site_add _ _ _ _ (by decide))
  exact one.append (two.append (three.append four))

def lengthMemory (s : State) : Memory :=
  (s.mem.write8 (s.readReg64 (.gpr 26)) ((s.readReg64 (.gpr 21)).truncate 8)).write8
    (s.readReg64 (.gpr 26) + 1) ((s.readReg64 (.gpr 23)).truncate 8)

theorem write_lengths {initial s : State} (entry : Entry initial) (frame : DataFrame initial s.mem)
    (live : s.status = .Running) (pc : s.pc = sitePC initial.pc 61)
    {i : Nat} (slot : i < capacity)
    (address : s.readReg64 (.gpr 26) = slotAddress initial i) :
    Replay initial.pc (continuation initial) s
      [.caller ⟨sitePC initial.pc 61, none, some (slotAddress initial i, 1)⟩,
       .caller ⟨sitePC initial.pc 62, none, some (slotAddress initial i + 1, 1)⟩]
      (storeAt s (lengthMemory s) (sitePC initial.pc 63)) ∧ DataFrame initial (lengthMemory s) := by
  have keyAddress : (slotRegion initial i 0 1).base = slotAddress initial i := by
    rw [slot_region_base]
    exact BitVec.add_zero _
  have valueAddress : (slotRegion initial i 1 1).base = slotAddress initial i + 1 := slot_region_base initial i 1 1
  have keyIn : (table initial).Contains (slotAddress initial i) :=
    slot_subset entry slot (off := 0) (width := 1) (by decide)
      ⟨0, by decide, by rw [keyAddress]; exact (BitVec.add_zero _).symm⟩
  have valueIn : (table initial).Contains (slotAddress initial i + 1) :=
    slot_subset entry slot (off := 1) (width := 1) (by decide)
      ⟨0, by decide, by rw [valueAddress]; exact (BitVec.add_zero _).symm⟩
  have keyWrite : s.mem.canWrite (slotAddress initial i) 1 = true := by
    rw [← keyAddress]
    exact write_piece _ _ (slot_fits slot (by decide)) frame.tableWrite
  have addZero : s.readReg64 (.gpr 26) + 0 = slotAddress initial i := by
    rw [address]
    exact BitVec.add_zero _
  obtain ⟨keyStep, keyFrame⟩ := store_byte_at (i := 61) (next := 62) entry frame live pc 21 26 0
    (slotAddress initial i) addZero rfl (site_add _ _ _ _ (by decide)) keyWrite keyIn
  let u := storeAt s (s.mem.write8 (slotAddress initial i) ((s.readReg64 (.gpr 21)).truncate 8)) (sitePC initial.pc 62)
  have valueWrite : u.mem.canWrite (slotAddress initial i + 1) 1 = true := by
    rw [← valueAddress]
    exact write_piece _ _ (slot_fits slot (by decide)) keyFrame.tableWrite
  have addOne : u.readReg64 (.gpr 26) + 1 = slotAddress initial i + 1 := by
    change s.readReg64 (.gpr 26) + 1 = _
    rw [address]
  obtain ⟨valueStep, valueFrame⟩ := store_byte_at (s := u) (i := 62) (next := 63) entry keyFrame live rfl 23 26 1
    (slotAddress initial i + 1) addOne rfl (site_add _ _ _ _ (by decide)) valueWrite valueIn
  have exactMem : (u.mem.write8 (slotAddress initial i + 1) ((u.readReg64 (.gpr 23)).truncate 8)) =
      lengthMemory s := by
    unfold lengthMemory
    rw [address]
    rfl
  exact ⟨by simpa only [exactMem] using keyStep.append valueStep, exactMem ▸ valueFrame⟩

def copyArgs (base : Address) (s : State) (xSrc xLength : BitVec 5)
    (off : Address) (afterSrc afterLength jump : Site) : State :=
  let a := writeAt s 0 (s.readReg64 (.gpr 26) + off) (sitePC base afterSrc)
  let b := writeAt a 1 (s.readReg64 (.gpr xSrc)) (sitePC base afterLength)
  writeAt b 2 (s.readReg64 (.gpr xLength)) (sitePC base jump)

theorem key_args {initial s : State} (entry : Entry initial)
    (loaded : ImageLoaded initial.pc s.mem) (live : s.status = .Running)
    (pc : s.pc = sitePC initial.pc 63) :
    Replay initial.pc (continuation initial) s ([63,64,65].map (marked initial))
      (copyArgs initial.pc s 20 21 8 64 65 66) := by
  let base := initial.pc
  let a := writeAt s 0 (s.readReg64 (.gpr 26) + 8) (sitePC base 64)
  let b := writeAt a 1 (s.readReg64 (.gpr 20)) (sitePC base 65)
  have one := add_immediate_at (i := 63) (next := 64) entry loaded live pc 0 26 8 rfl
    (site_add _ _ _ _ (by decide))
  have two := move_at (s := a) (i := 64) (next := 65) entry loaded live rfl 1 20 (by decide) rfl
    (site_add _ _ _ _ (by decide))
  have three := move_at (s := b) (i := 65) (next := 66) entry loaded live rfl 2 21 (by decide) rfl
    (site_add _ _ _ _ (by decide))
  exact one.append (two.append three)

theorem value_args {initial s : State} (entry : Entry initial)
    (loaded : ImageLoaded initial.pc s.mem) (live : s.status = .Running)
    (pc : s.pc = sitePC initial.pc 67) :
    Replay initial.pc (continuation initial) s ([67,68,69].map (marked initial))
      (copyArgs initial.pc s 22 23 24 68 69 70) := by
  let base := initial.pc
  let a := writeAt s 0 (s.readReg64 (.gpr 26) + 24) (sitePC base 68)
  let b := writeAt a 1 (s.readReg64 (.gpr 22)) (sitePC base 69)
  have one := add_immediate_at (i := 67) (next := 68) entry loaded live pc 0 26 24 rfl
    (site_add _ _ _ _ (by decide))
  have two := move_at (s := a) (i := 68) (next := 69) entry loaded live rfl 1 22 (by decide) rfl
    (site_add _ _ _ _ (by decide))
  have three := move_at (s := b) (i := 69) (next := 70) entry loaded live rfl 2 23 (by decide) rfl
    (site_add _ _ _ _ (by decide))
  exact one.append (two.append three)

end Discv5.EntrySet.ARM64
