import Proofs.Discv5EntrySetARM64Scalar
import Proofs.Discv5EntrySetARM64ShiftMemory
import Proofs.Discv5EntrySetARM64WriteCopy

namespace Discv5.EntrySet.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.MsgField.ARM64 (writeAt)

set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

def shiftArgs (base : Address) (s : State) : State :=
  let a := writeAt s 9 96 (sitePC base 47)
  let b := writeAt a 9 (s.readReg64 (.gpr 26) * 96) (sitePC base 48)
  let c := writeAt b 0 (s.readReg64 (.gpr 19) + 504) (sitePC base 49)
  let dst := s.readReg64 (.gpr 19) + 504 + s.readReg64 (.gpr 26) * 96
  let d := writeAt c 0 dst (sitePC base 50)
  let e := writeAt d 1 (dst - 96) (sitePC base 51)
  writeAt e 2 96 (sitePC base 52)

theorem shift_args {initial s : State} (entry : Entry initial)
    (loaded : ImageLoaded initial.pc s.mem) (live : s.status = .Running)
    (pc : s.pc = sitePC initial.pc 46) :
    Replay initial.pc (continuation initial) s ([46,47,48,49,50,51].map (marked initial))
      (shiftArgs initial.pc s) := by
  let base := initial.pc
  let a := writeAt s 9 96 (sitePC base 47)
  let b := writeAt a 9 (s.readReg64 (.gpr 26) * 96) (sitePC base 48)
  let c := writeAt b 0 (s.readReg64 (.gpr 19) + 504) (sitePC base 49)
  let dst := s.readReg64 (.gpr 19) + 504 + s.readReg64 (.gpr 26) * 96
  let d := writeAt c 0 dst (sitePC base 50)
  let e := writeAt d 1 (dst - 96) (sitePC base 51)
  have one := constant_at (i := 46) (next := 47) entry loaded live pc 9 96 (by decide) rfl
    (site_add _ _ _ _ (by decide))
  have two := multiply_at (s := a) (i := 47) (next := 48) entry loaded live rfl 9 26 9 rfl
    (site_add _ _ _ _ (by decide))
  have three := add_immediate_at (s := b) (i := 48) (next := 49) entry loaded live rfl 0 19 504 rfl
    (site_add _ _ _ _ (by decide))
  have four := add_register_at (s := c) (i := 49) (next := 50) entry loaded live rfl 0 0 9 rfl
    (site_add _ _ _ _ (by decide))
  have five := sub_immediate_at (s := d) (i := 50) (next := 51) entry loaded live rfl 1 0 96 rfl
    (site_add _ _ _ _ (by decide))
  have six := constant_at (s := e) (i := 51) (next := 52) entry loaded live rfl 2 96 (by decide) rfl
    (site_add _ _ _ _ (by decide))
  exact one.append (two.append (three.append (four.append (five.append six))))

theorem shiftArgs_destination {initial s : State} {j : Nat}
    (state : s.readReg64 (.gpr 19) = stateAddress initial)
    (index : s.readReg64 (.gpr 26) = BitVec.ofNat 64 j) :
    Discv5.Copy.ARM64.destination (shiftArgs initial.pc s) = (slotRegion initial j 0 slotSize).base := by
  change s.readReg64 (.gpr 19) + 504 + s.readReg64 (.gpr 26) * 96 = _
  rw [state, index, slot_region_base]
  simp only [slotAddress, tableAddress, entriesOffset, slotSize, BitVec.ofNat_mul, BitVec.add_zero]
  rw [BitVec.mul_comm]
  rfl

theorem shiftArgs_source {initial s : State} {j : Nat}
    (state : s.readReg64 (.gpr 19) = stateAddress initial)
    (index : s.readReg64 (.gpr 26) = BitVec.ofNat 64 j) (positive : 0 < j) :
    Discv5.Copy.ARM64.source (shiftArgs initial.pc s) = (slotRegion initial (j - 1) 0 slotSize).base := by
  change s.readReg64 (.gpr 19) + 504 + s.readReg64 (.gpr 26) * 96 - 96 = _
  rw [state, index, slot_region_base]
  simp only [slotAddress, tableAddress, entriesOffset, slotSize, BitVec.add_zero]
  have dec : BitVec.ofNat 64 j * 96 = BitVec.ofNat 64 (96 * (j - 1)) + 96#64 := by
    rw [BitVec.mul_comm]
    change BitVec.ofNat 64 96 * BitVec.ofNat 64 j = BitVec.ofNat 64 (96 * (j - 1)) + BitVec.ofNat 64 96
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, show 96 * j = 96 * (j - 1) + 96 by omega]
  rw [dec, ← BitVec.add_assoc]
  change (stateAddress initial + 504#64 + BitVec.ofNat 64 (96 * (j - 1))) + 96#64 - 96#64 = _
  rw [BitVec.add_sub_cancel]

theorem shiftArgs_keep (base : Address) (s : State) (r : BitVec 5)
    (lo : 19 ≤ r.toNat) (hi : r.toNat ≤ 29) :
    (shiftArgs base s).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  have r0 : r ≠ 0#5 := by intro eq; subst r; contradiction
  have r1 : r ≠ 1#5 := by intro eq; subst r; contradiction
  have r2 : r ≠ 2#5 := by intro eq; subst r; contradiction
  have r9 : r ≠ 9#5 := by intro eq; subst r; contradiction
  have r31 : r ≠ 31#5 := by intro eq; subst r; contradiction
  simp [shiftArgs, writeAt, State.setPC, State.readReg64, State.writeReg64,
    RegFile.read, RegFile.write, r0, r1, r2, r9, r31]

/-- Exact linked copy of the old slot into its successor. The source and
destination are distinct, and the whole 96 bytes, including padding, move. -/
theorem shift_transfer {initial s : State} (copy : CheckedCopy) (entry : Entry initial)
    (frame : DataFrame initial s.mem) (live : s.status = .Running) (aligned : s.sp.toNat % 16 = 0)
    (pc : s.pc = sitePC initial.pc 46) {j : Nat} (positive : 0 < j) (fit : j < capacity)
    (state : s.readReg64 (.gpr 19) = stateAddress initial)
    (index : s.readReg64 (.gpr 26) = BitVec.ofNat 64 j) :
    ∃ (t : State) (copied : List Discv5.Copy.ARM64.Observation),
      Replay initial.pc (continuation initial) s
        (([46,47,48,49,50,51,52].map (marked initial)) ++ copied.map Event.copy) t ∧
      t.pc = sitePC initial.pc 53 ∧ t.status = .Running ∧
      t.mem = shiftSlot initial s.mem j ∧ DataFrame initial t.mem ∧
      t.sp = s.sp ∧
      copied = Discv5.Copy.ARM64.callTrace (copyPC initial.pc)
        (slotRegion initial j 0 slotSize).base (slotRegion initial (j-1) 0 slotSize).base slotSize ∧
      ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 29 →
        t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  let args := shiftArgs initial.pc s
  have authority : CopyAuthority initial args := frame.copy_authority entry live aligned
  have destination : Discv5.Copy.ARM64.destination args = (slotRegion initial j 0 slotSize).base :=
    shiftArgs_destination state index
  have source : Discv5.Copy.ARM64.source args = (slotRegion initial (j - 1) 0 slotSize).base :=
    shiftArgs_source state index positive
  have loan := shift_loan entry authority positive fit ⟨source, destination, rfl⟩
  have permitted (i : Nat) (inside : i < Discv5.Copy.ARM64.size args) :
      (table initial).Contains (Discv5.Copy.ARM64.destination args + BitVec.ofNat 64 i) := by
    rw [destination]
    exact slot_subset entry fit (off := 0) (width := slotSize) (by simp) ⟨i, inside, rfl⟩
  obtain ⟨t, copied, child, returned, running, bytes, finalFrame, sp, trace, reg⟩ :=
    transfer_payload (s := args) copy entry frame live (site := 52) (next := 53) (.inl rfl) rfl
      (site_add _ _ _ _ (by decide)) loan permitted
  rw [destination, source] at bytes
  have all := (shift_args entry (frame.caller_image entry) live pc).append child
  refine ⟨t, copied, all, returned, running, bytes, finalFrame, sp, ?_, ?_⟩
  · rwa [destination, source] at trace
  · intro r lo hi
    exact (reg r (by omega) hi).trans (shiftArgs_keep initial.pc s r lo hi)

end Discv5.EntrySet.ARM64
