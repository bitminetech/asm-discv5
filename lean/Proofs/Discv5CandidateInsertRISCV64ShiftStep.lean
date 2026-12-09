import Proofs.Discv5CandidateInsertRISCV64CopyCall

namespace Discv5.CandidateInsert.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.CandidateFind.RISCV64 (lowProduct scale_product)

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

private theorem dec_index {j : Nat} (positive : 0 < j) :
    BitVec.ofNat 64 j + (-1#12).signExtend 64 = BitVec.ofNat 64 (j - 1) := by
  have step : BitVec.ofNat 64 j = BitVec.ofNat 64 (j - 1) + 1#64 := by
    rw [show (1#64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.sub_add_cancel positive]
  rw [step, BitVec.add_assoc]
  exact BitVec.add_zero _

theorem shift_step {p : Placement} {s t : Machine} {base : Address} {i j : Nat}
    (entry : Entry p s base) (checked : Checked)
    (start : ShiftRegisters p s base 45 i j t) (more : i < j) (fit : j < capacity) :
    ∃ trace u, Replay base (link s) t trace u ∧ ShiftRegisters p s base 45 i (j-1) u ∧
      (∀ k < 112, (view p u).byteAt (slot s j + BitVec.ofNat 64 k) =
        (view p t).byteAt (slot s (j-1) + BitVec.ofNat 64 k)) ∧
      (∀ a, ¬(⟨slot s j,112⟩ : Region).Contains a → (Readable p s a ∨ Writable s a) →
        u.mem[(p.physical a).toNat]? = t.mem[(p.physical a).toNat]?) := by
  let index := BitVec.ofNat 64 i
  let current := BitVec.ofNat 64 j
  let previous := BitVec.ofNat 64 (j-1)
  have previousFit : j - 1 < capacity := by omega
  have branchTest : (if false then decide (index.toNat < current.toNat)
      else decide (current.toNat ≤ index.toNat)) = false := by
    change decide ((BitVec.ofNat 64 j).toNat ≤ (BitVec.ofNat 64 i).toNat) = false
    rw [bitvec_index (by omega : j ≤ capacity), bitvec_index (by omega : i ≤ capacity)]
    exact decide_eq_false (Nat.not_le_of_lt more)
  obtain ⟨a, ca⟩ := start.cursor.orderAt (j := (46 : SiteIndex)) entry .x19 .x20 index current false false 34
    (by simpa [prepared, Gpr.read, read_put_other] using start.indexReg)
    (by simpa [prepared, Gpr.read, read_put_other] using start.nextReg) rfl branchTest rfl
  obtain ⟨b, cb⟩ := ca.addAt (j := (47 : SiteIndex)) entry .x20 .x20 current (-1)
    (by simpa [prepared, Gpr.read, jumpTo, read_put_other] using start.nextReg) rfl rfl
  obtain ⟨c, cc⟩ := cb.addAt (j := (48 : SiteIndex)) entry .x17 .zero 0 112 rfl rfl rfl
  have dec : current + (-1#12).signExtend 64 = previous := dec_index (by omega)
  obtain ⟨d, cd⟩ := cc.multiplyAt (j := (49 : SiteIndex)) entry .x11 .x20 .x17 previous 112
    (by simpa [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put] using congrArg some dec)
    (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]) rfl rfl
  obtain ⟨e, ce⟩ := cd.sumAt (j := (50 : SiteIndex)) entry .x11 .x11 .x9
      (BitVec.ofNat 64 ((j-1) * 112)) (lookup s)
    (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put, previous, scale_product _ previousFit])
    (by simpa [prepared, Gpr.read, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.lookupReg) rfl rfl
  obtain ⟨f, cf⟩ := ce.addAt (j := (51 : SiteIndex)) entry .x11 .x11
      (BitVec.ofNat 64 ((j-1) * 112) + lookup s) 56
    (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]) rfl rfl
  obtain ⟨g, cg⟩ := cf.addAt (j := (52 : SiteIndex)) entry .x10 .x11 (slot s (j-1)) 112
    (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put, scaled_slot]) rfl rfl
  obtain ⟨h, ch⟩ := cg.addAt (j := (53 : SiteIndex)) entry .x12 .zero 0 112 rfl rfl rfl
  obtain ⟨edge, frame, pc, returnReg, _⟩ := enter_child entry ch.frame 53 .copy ch.pc (-10416)
    rfl rfl rfl (child_halfword entry .copy)
  have sourceSame : j - 1 + 1 = j := by omega
  let t46 := jumpTo t (sitePC base 46)
  let t47 := writeAdvance base 46 t46 .x20 (current + (-1#12).signExtend 64) (sitePC base 47)
  let t48 := writeAdvance base 47 t47 .x17 (0 + (112#12).signExtend 64) (sitePC base 48)
  let t49 := writeAdvance base 48 t48 .x11
    (mult_to_bits_half lowProduct.signed_rs1 lowProduct.signed_rs2 previous 112#64 lowProduct.result_part) (sitePC base 49)
  let t50 := writeAdvance base 49 t49 .x11 (BitVec.ofNat 64 ((j-1) * 112) + lookup s) (sitePC base 50)
  let t51 := writeAdvance base 50 t50 .x11 ((BitVec.ofNat 64 ((j-1) * 112) + lookup s) + (56#12).signExtend 64) (sitePC base 51)
  let t52 := writeAdvance base 51 t51 .x10 (slot s (j-1) + (112#12).signExtend 64) (sitePC base 52)
  let t53 := writeAdvance base 52 t52 .x12 (0 + (112#12).signExtend 64) (sitePC base 53)
  let copyStart := enterChild base 144 .copy t53
  have gotDst : copyStart.regs.get? .x10 = some (slot s j) := by
    simp [copyStart, t53, t52, enterChild, prepared, Gpr.write, writeAdvance, read_put_other, read_put, slot_succ, sourceSame]
  have gotSrc : copyStart.regs.get? .x11 = some (slot s (j-1)) := by
    simp [copyStart, t53, t52, t51, enterChild, prepared, Gpr.write, writeAdvance, read_put_other, read_put, scaled_slot]
  have gotLen : copyStart.regs.get? .x12 = some (BitVec.ofNat 64 112) := by
    simp [copyStart, t53, enterChild, prepared, Gpr.write, writeAdvance, read_put_other, read_put]
  have gotSp : copyStart.regs.get? .x2 = some (callerStack s).base := by
    simpa [copyStart, enterChild, read_put_other] using ch.stack
  obtain ⟨trace, u, call, at54, copied⟩ :=
    run_copy entry checked frame (by decide +kernel : (144, Callee.copy) ∈ calls)
      pc gotDst gotSrc gotLen returnReg gotSp (by decide) (slot_valid entry previousFit) (slot_valid entry fit)
      (slot_disjoint entry previousFit fit (by omega))
      (fun a own => .inr (.inr (.inr (.inl (table_within_lookup entry (slot_in_table entry previousFit own))))))
      (fun a own => slot_in_table entry fit own)
  have after : Cursor p s base 54 u := ⟨copied.frame, at54, copied.stack.trans gotSp⟩
  obtain ⟨back, out⟩ := after.jumpAt (j := (45 : SiteIndex)) entry (-32) rfl rfl
  have readBack (r : Register) (stays : Discv5.Copy.RISCV64.WritableRegister r = false)
      (pc : r ≠ .PC) (next : r ≠ .nextPC) :
      (jumpTo u (sitePC base 45)).regs.get? r = copyStart.regs.get? r :=
    (read_put_other _ _ _ _ pc).trans ((read_put_other _ _ _ _ next).trans (copied.registers r stays))
  have prefixRun := ((((((a.append b).append c).append d).append e).append f).append g).append h
  refine ⟨_, _, ((prefixRun.append edge).append call).append back,
    ⟨out, ?_, ?_, ?_, ?_, ?_⟩, copied.writes, copied.outside⟩
  · exact (copied.keepSpills entry (fun a own => slot_in_table entry fit own) (start.spills.same rfl)).same rfl
  · rw [readBack .x9 rfl (by decide) (by decide)]
    simpa [copyStart, t53, t52, t51, t50, t49, t48, t47, t46, enterChild, prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.lookupReg
  · rw [readBack .x18 rfl (by decide) (by decide)]
    simpa [copyStart, t53, t52, t51, t50, t49, t48, t47, t46, enterChild, prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.nodeReg
  · rw [readBack .x19 rfl (by decide) (by decide)]
    simpa [copyStart, t53, t52, t51, t50, t49, t48, t47, t46, enterChild, prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.indexReg
  · rw [readBack .x20 rfl (by decide) (by decide)]
    simpa [copyStart, t53, t52, t51, t50, t49, t48, t47, enterChild, prepared, Gpr.write, writeAdvance, jumpTo, read_put_other, read_put, previous]
      using congrArg some dec


theorem shift_step_count {p : Placement} {s t : Machine} {base : Address} {i j : Nat}
    (entry : Entry p s base) (checked : Checked)
    (start : ShiftRegisters p s base 45 i j t) (more : i < j) (fit : j < capacity) :
    ∃ trace u, Replay base (link s) t trace u ∧ ShiftRegisters p s base 45 i (j-1) u ∧
      (∀ k < 112, (view p u).byteAt (slot s j + BitVec.ofNat 64 k) =
        (view p t).byteAt (slot s (j-1) + BitVec.ofNat 64 k)) ∧
      (∀ a, ¬(⟨slot s j,112⟩ : Region).Contains a → (Readable p s a ∨ Writable s a) →
        u.mem[(p.physical a).toNat]? = t.mem[(p.physical a).toNat]?) ∧ trace.length = 796 := by
  let index := BitVec.ofNat 64 i
  let current := BitVec.ofNat 64 j
  let previous := BitVec.ofNat 64 (j-1)
  have previousFit : j - 1 < capacity := by omega
  have branchTest : (if false then decide (index.toNat < current.toNat)
      else decide (current.toNat ≤ index.toNat)) = false := by
    change decide ((BitVec.ofNat 64 j).toNat ≤ (BitVec.ofNat 64 i).toNat) = false
    rw [bitvec_index (by omega : j ≤ capacity), bitvec_index (by omega : i ≤ capacity)]
    exact decide_eq_false (Nat.not_le_of_lt more)
  obtain ⟨a, ca⟩ := start.cursor.orderAt (j := (46 : SiteIndex)) entry .x19 .x20 index current false false 34
    (by simpa [prepared, Gpr.read, read_put_other] using start.indexReg)
    (by simpa [prepared, Gpr.read, read_put_other] using start.nextReg) rfl branchTest rfl
  obtain ⟨b, cb⟩ := ca.addAt (j := (47 : SiteIndex)) entry .x20 .x20 current (-1)
    (by simpa [prepared, Gpr.read, jumpTo, read_put_other] using start.nextReg) rfl rfl
  obtain ⟨c, cc⟩ := cb.addAt (j := (48 : SiteIndex)) entry .x17 .zero 0 112 rfl rfl rfl
  have dec : current + (-1#12).signExtend 64 = previous := dec_index (by omega)
  obtain ⟨d, cd⟩ := cc.multiplyAt (j := (49 : SiteIndex)) entry .x11 .x20 .x17 previous 112
    (by simpa [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put] using congrArg some dec)
    (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]) rfl rfl
  obtain ⟨e, ce⟩ := cd.sumAt (j := (50 : SiteIndex)) entry .x11 .x11 .x9
      (BitVec.ofNat 64 ((j-1) * 112)) (lookup s)
    (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put, previous, scale_product _ previousFit])
    (by simpa [prepared, Gpr.read, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.lookupReg) rfl rfl
  obtain ⟨f, cf⟩ := ce.addAt (j := (51 : SiteIndex)) entry .x11 .x11
      (BitVec.ofNat 64 ((j-1) * 112) + lookup s) 56
    (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]) rfl rfl
  obtain ⟨g, cg⟩ := cf.addAt (j := (52 : SiteIndex)) entry .x10 .x11 (slot s (j-1)) 112
    (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put, scaled_slot]) rfl rfl
  obtain ⟨h, ch⟩ := cg.addAt (j := (53 : SiteIndex)) entry .x12 .zero 0 112 rfl rfl rfl
  obtain ⟨edge, frame, pc, returnReg, _⟩ := enter_child entry ch.frame 53 .copy ch.pc (-10416)
    rfl rfl rfl (child_halfword entry .copy)
  have sourceSame : j - 1 + 1 = j := by omega
  let t46 := jumpTo t (sitePC base 46)
  let t47 := writeAdvance base 46 t46 .x20 (current + (-1#12).signExtend 64) (sitePC base 47)
  let t48 := writeAdvance base 47 t47 .x17 (0 + (112#12).signExtend 64) (sitePC base 48)
  let t49 := writeAdvance base 48 t48 .x11
    (mult_to_bits_half lowProduct.signed_rs1 lowProduct.signed_rs2 previous 112#64 lowProduct.result_part) (sitePC base 49)
  let t50 := writeAdvance base 49 t49 .x11 (BitVec.ofNat 64 ((j-1) * 112) + lookup s) (sitePC base 50)
  let t51 := writeAdvance base 50 t50 .x11 ((BitVec.ofNat 64 ((j-1) * 112) + lookup s) + (56#12).signExtend 64) (sitePC base 51)
  let t52 := writeAdvance base 51 t51 .x10 (slot s (j-1) + (112#12).signExtend 64) (sitePC base 52)
  let t53 := writeAdvance base 52 t52 .x12 (0 + (112#12).signExtend 64) (sitePC base 53)
  let copyStart := enterChild base 144 .copy t53
  have gotDst : copyStart.regs.get? .x10 = some (slot s j) := by
    simp [copyStart, t53, t52, enterChild, prepared, Gpr.write, writeAdvance, read_put_other, read_put, slot_succ, sourceSame]
  have gotSrc : copyStart.regs.get? .x11 = some (slot s (j-1)) := by
    simp [copyStart, t53, t52, t51, enterChild, prepared, Gpr.write, writeAdvance, read_put_other, read_put, scaled_slot]
  have gotLen : copyStart.regs.get? .x12 = some (BitVec.ofNat 64 112) := by
    simp [copyStart, t53, enterChild, prepared, Gpr.write, writeAdvance, read_put_other, read_put]
  have gotSp : copyStart.regs.get? .x2 = some (callerStack s).base := by
    simpa [copyStart, enterChild, read_put_other] using ch.stack
  obtain ⟨trace, u, call, at54, copied, callLength⟩ :=
    run_copy_count entry checked frame (by decide +kernel : (144, Callee.copy) ∈ calls)
      pc gotDst gotSrc gotLen returnReg gotSp (by decide) (slot_valid entry previousFit) (slot_valid entry fit)
      (slot_disjoint entry previousFit fit (by omega))
      (fun a own => .inr (.inr (.inr (.inl (table_within_lookup entry (slot_in_table entry previousFit own))))))
      (fun a own => slot_in_table entry fit own)
  have after : Cursor p s base 54 u := ⟨copied.frame, at54, copied.stack.trans gotSp⟩
  obtain ⟨back, out⟩ := after.jumpAt (j := (45 : SiteIndex)) entry (-32) rfl rfl
  have readBack (r : Register) (stays : Discv5.Copy.RISCV64.WritableRegister r = false)
      (pc : r ≠ .PC) (next : r ≠ .nextPC) :
      (jumpTo u (sitePC base 45)).regs.get? r = copyStart.regs.get? r :=
    (read_put_other _ _ _ _ pc).trans ((read_put_other _ _ _ _ next).trans (copied.registers r stays))
  have prefixRun := ((((((a.append b).append c).append d).append e).append f).append g).append h
  refine ⟨_, _, ((prefixRun.append edge).append call).append back,
    ⟨out, ?_, ?_, ?_, ?_, ?_⟩, copied.writes, copied.outside, ?_⟩
  · exact (copied.keepSpills entry (fun a own => slot_in_table entry fit own) (start.spills.same rfl)).same rfl
  · rw [readBack .x9 rfl (by decide) (by decide)]
    simpa [copyStart, t53, t52, t51, t50, t49, t48, t47, t46, enterChild, prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.lookupReg
  · rw [readBack .x18 rfl (by decide) (by decide)]
    simpa [copyStart, t53, t52, t51, t50, t49, t48, t47, t46, enterChild, prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.nodeReg
  · rw [readBack .x19 rfl (by decide) (by decide)]
    simpa [copyStart, t53, t52, t51, t50, t49, t48, t47, t46, enterChild, prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.indexReg
  · rw [readBack .x20 rfl (by decide) (by decide)]
    simpa [copyStart, t53, t52, t51, t50, t49, t48, t47, enterChild, prepared, Gpr.write, writeAdvance, jumpTo, read_put_other, read_put, previous]
      using congrArg some dec

  · simp [prefixRun, List.length_append, callLength]

end Discv5.CandidateInsert.RISCV64
