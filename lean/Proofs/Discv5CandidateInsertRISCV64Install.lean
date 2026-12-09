import Proofs.Discv5CandidateInsertRISCV64Shift

namespace Discv5.CandidateInsert.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view patchWord)
open Discv5.CandidateFind.RISCV64 (lowProduct scale_product)

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

structure InstallRegisters (p : Placement) (s : Machine) (base : Address) (site : SiteIndex)
    (i : Nat) (t : Machine) : Prop where
  cursor : Cursor p s base site t
  spills : SpillIntact p s t
  lookupReg : t.regs.get? .x9 = some (lookup s)
  slotReg : t.regs.get? .x21 = some (slot s i)

theorem install_copy {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (checked : Checked)
    (start : ShiftRegisters p s base 55 i i t) (fit : i < capacity) :
    ∃ trace u, Replay base (link s) t trace u ∧ InstallRegisters p s base 63 i u ∧
      (∀ j < 104, (view p u).byteAt (slot s i + BitVec.ofNat 64 j) = (view p t).byteAt (node s + BitVec.ofNat 64 j)) ∧
      (∀ a, ¬(⟨slot s i,104⟩ : Region).Contains a → (Readable p s a ∨ Writable s a) →
        u.mem[(p.physical a).toNat]? = t.mem[(p.physical a).toNat]?) := by
  let index := BitVec.ofNat 64 i
  obtain ⟨a, ca⟩ := start.cursor.addAt (j := (56 : SiteIndex)) entry .x17 .zero 0 112 rfl rfl rfl
  obtain ⟨b, cb⟩ := ca.multiplyAt (j := (57 : SiteIndex)) entry .x21 .x19 .x17 index 112
    (by simpa [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other] using start.indexReg)
    (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]) rfl rfl
  obtain ⟨c, cc⟩ := cb.sumAt (j := (58 : SiteIndex)) entry .x21 .x21 .x9
    (BitVec.ofNat 64 (i * 112)) (lookup s)
    (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put, index, scale_product i fit])
    (by simpa [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other] using start.lookupReg) rfl rfl
  obtain ⟨d, cd⟩ := cc.addAt (j := (59 : SiteIndex)) entry .x21 .x21
    (BitVec.ofNat 64 (i * 112) + lookup s) 56
    (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]) rfl rfl
  obtain ⟨e, ce⟩ := cd.moveAt (j := (60 : SiteIndex)) entry .x10 .x21 (slot s i)
    (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put, scaled_slot]) rfl rfl
  obtain ⟨f, cf⟩ := ce.moveAt (j := (61 : SiteIndex)) entry .x11 .x18 (node s)
    (by simpa [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other] using start.nodeReg) rfl rfl
  obtain ⟨g, cg⟩ := cf.addAt (j := (62 : SiteIndex)) entry .x12 .zero 0 104 rfl rfl rfl
  let t56 := writeAdvance base 55 t .x17 (0 + (112#12).signExtend 64) (sitePC base 56)
  let t57 := writeAdvance base 56 t56 .x21
    (mult_to_bits_half lowProduct.signed_rs1 lowProduct.signed_rs2 index 112#64 lowProduct.result_part) (sitePC base 57)
  let t58 := writeAdvance base 57 t57 .x21 (BitVec.ofNat 64 (i * 112) + lookup s) (sitePC base 58)
  let t59 := writeAdvance base 58 t58 .x21 ((BitVec.ofNat 64 (i * 112) + lookup s) + (56#12).signExtend 64) (sitePC base 59)
  let t60 := writeAdvance base 59 t59 .x10 (slot s i) (sitePC base 60)
  let t61 := writeAdvance base 60 t60 .x11 (node s) (sitePC base 61)
  let t62 := writeAdvance base 61 t61 .x12 (0 + (104#12).signExtend 64) (sitePC base 62)
  let before := enterChild base 172 .copy t62
  obtain ⟨edge, frame, pc, returnReg, _⟩ := enter_child entry cg.frame 62 .copy cg.pc (-10444)
    rfl rfl rfl (child_halfword entry .copy)
  have dst : before.regs.get? .x10 = some (slot s i) := by
    simp [before, t62, t61, t60, enterChild, prepared, Gpr.write, writeAdvance, read_put_other, read_put]
  have src : before.regs.get? .x11 = some (node s) := by
    simp [before, t62, t61, enterChild, prepared, Gpr.write, writeAdvance, read_put_other, read_put]
  have length : before.regs.get? .x12 = some (BitVec.ofNat 64 104) := by
    simp [before, t62, enterChild, prepared, Gpr.write, writeAdvance, read_put_other, read_put]
  have sp : before.regs.get? .x2 = some (callerStack s).base := by
    simpa [before, enterChild, read_put_other] using cg.stack
  have table (a : Address) (inside : (⟨slot s i,104⟩ : Region).Contains a) : (tableLoan s).Contains a := by
    apply slot_in_table entry fit
    change (slot s i).toNat ≤ a.toNat ∧ a.toNat < (slot s i).toNat + 104 at inside
    change (slot s i).toNat ≤ a.toNat ∧ a.toNat < (slot s i).toNat + 112
    omega
  have dstValid : (⟨slot s i,104⟩ : Region).Valid := by
    have field := slot_valid entry fit
    change (slot s i).toNat + 112 ≤ 2^64 at field
    change (slot s i).toNat + 104 ≤ 2^64
    omega
  have apart : (⟨node s,104⟩ : Region).Disjoint ⟨slot s i,104⟩ := by
    intro addr left right
    exact (entry.stableSeparate addr (.inr (.inr (table addr right)))).2.2 left
  obtain ⟨trace, u, call, at63, copied⟩ :=
    run_copy entry checked frame (by decide +kernel : (172, Callee.copy) ∈ calls) pc dst src length returnReg sp
      (by decide) entry.nodeValid dstValid apart (fun _ own => .inr (.inr (.inl own))) table
  have path := ((((((a.append b).append c).append d).append e).append f).append g).append edge
  have after : Cursor p s base 63 u := ⟨copied.frame, at63, copied.stack.trans sp⟩
  refine ⟨_, u, path.append call,
    ⟨after, copied.keepSpills entry table (start.spills.same rfl), ?_, ?_⟩,
    copied.writes, copied.outside⟩
  · rw [copied.registers .x9 rfl]
    simpa [before, t62, t61, t60, t59, t58, t57, t56, enterChild, prepared, Gpr.write, writeAdvance,
      read_put_other] using start.lookupReg
  · rw [copied.registers .x21 rfl]
    simp [before, t62, t61, t60, t59, enterChild, prepared, Gpr.write, writeAdvance, read_put_other, read_put, scaled_slot]


theorem install_copy_count {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (checked : Checked)
    (start : ShiftRegisters p s base 55 i i t) (fit : i < capacity) :
    ∃ trace u, Replay base (link s) t trace u ∧ InstallRegisters p s base 63 i u ∧
      (∀ j < 104, (view p u).byteAt (slot s i + BitVec.ofNat 64 j) = (view p t).byteAt (node s + BitVec.ofNat 64 j)) ∧
      (∀ a, ¬(⟨slot s i,104⟩ : Region).Contains a → (Readable p s a ∨ Writable s a) →
        u.mem[(p.physical a).toNat]? = t.mem[(p.physical a).toNat]?) ∧ trace.length = 738 := by
  let index := BitVec.ofNat 64 i
  obtain ⟨a, ca⟩ := start.cursor.addAt (j := (56 : SiteIndex)) entry .x17 .zero 0 112 rfl rfl rfl
  obtain ⟨b, cb⟩ := ca.multiplyAt (j := (57 : SiteIndex)) entry .x21 .x19 .x17 index 112
    (by simpa [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other] using start.indexReg)
    (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]) rfl rfl
  obtain ⟨c, cc⟩ := cb.sumAt (j := (58 : SiteIndex)) entry .x21 .x21 .x9
    (BitVec.ofNat 64 (i * 112)) (lookup s)
    (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put, index, scale_product i fit])
    (by simpa [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other] using start.lookupReg) rfl rfl
  obtain ⟨d, cd⟩ := cc.addAt (j := (59 : SiteIndex)) entry .x21 .x21
    (BitVec.ofNat 64 (i * 112) + lookup s) 56
    (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]) rfl rfl
  obtain ⟨e, ce⟩ := cd.moveAt (j := (60 : SiteIndex)) entry .x10 .x21 (slot s i)
    (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put, scaled_slot]) rfl rfl
  obtain ⟨f, cf⟩ := ce.moveAt (j := (61 : SiteIndex)) entry .x11 .x18 (node s)
    (by simpa [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other] using start.nodeReg) rfl rfl
  obtain ⟨g, cg⟩ := cf.addAt (j := (62 : SiteIndex)) entry .x12 .zero 0 104 rfl rfl rfl
  let t56 := writeAdvance base 55 t .x17 (0 + (112#12).signExtend 64) (sitePC base 56)
  let t57 := writeAdvance base 56 t56 .x21
    (mult_to_bits_half lowProduct.signed_rs1 lowProduct.signed_rs2 index 112#64 lowProduct.result_part) (sitePC base 57)
  let t58 := writeAdvance base 57 t57 .x21 (BitVec.ofNat 64 (i * 112) + lookup s) (sitePC base 58)
  let t59 := writeAdvance base 58 t58 .x21 ((BitVec.ofNat 64 (i * 112) + lookup s) + (56#12).signExtend 64) (sitePC base 59)
  let t60 := writeAdvance base 59 t59 .x10 (slot s i) (sitePC base 60)
  let t61 := writeAdvance base 60 t60 .x11 (node s) (sitePC base 61)
  let t62 := writeAdvance base 61 t61 .x12 (0 + (104#12).signExtend 64) (sitePC base 62)
  let before := enterChild base 172 .copy t62
  obtain ⟨edge, frame, pc, returnReg, _⟩ := enter_child entry cg.frame 62 .copy cg.pc (-10444)
    rfl rfl rfl (child_halfword entry .copy)
  have dst : before.regs.get? .x10 = some (slot s i) := by
    simp [before, t62, t61, t60, enterChild, prepared, Gpr.write, writeAdvance, read_put_other, read_put]
  have src : before.regs.get? .x11 = some (node s) := by
    simp [before, t62, t61, enterChild, prepared, Gpr.write, writeAdvance, read_put_other, read_put]
  have length : before.regs.get? .x12 = some (BitVec.ofNat 64 104) := by
    simp [before, t62, enterChild, prepared, Gpr.write, writeAdvance, read_put_other, read_put]
  have sp : before.regs.get? .x2 = some (callerStack s).base := by
    simpa [before, enterChild, read_put_other] using cg.stack
  have table (a : Address) (inside : (⟨slot s i,104⟩ : Region).Contains a) : (tableLoan s).Contains a := by
    apply slot_in_table entry fit
    change (slot s i).toNat ≤ a.toNat ∧ a.toNat < (slot s i).toNat + 104 at inside
    change (slot s i).toNat ≤ a.toNat ∧ a.toNat < (slot s i).toNat + 112
    omega
  have dstValid : (⟨slot s i,104⟩ : Region).Valid := by
    have field := slot_valid entry fit
    change (slot s i).toNat + 112 ≤ 2^64 at field
    change (slot s i).toNat + 104 ≤ 2^64
    omega
  have apart : (⟨node s,104⟩ : Region).Disjoint ⟨slot s i,104⟩ := by
    intro addr left right
    exact (entry.stableSeparate addr (.inr (.inr (table addr right)))).2.2 left
  obtain ⟨trace, u, call, at63, copied, callLength⟩ :=
    run_copy_count entry checked frame (by decide +kernel : (172, Callee.copy) ∈ calls) pc dst src length returnReg sp
      (by decide) entry.nodeValid dstValid apart (fun _ own => .inr (.inr (.inl own))) table
  have path := ((((((a.append b).append c).append d).append e).append f).append g).append edge
  have after : Cursor p s base 63 u := ⟨copied.frame, at63, copied.stack.trans sp⟩
  refine ⟨_, u, path.append call,
    ⟨after, copied.keepSpills entry table (start.spills.same rfl), ?_, ?_⟩,
    copied.writes, copied.outside, ?_⟩
  · rw [copied.registers .x9 rfl]
    simpa [before, t62, t61, t60, t59, t58, t57, t56, enterChild, prepared, Gpr.write, writeAdvance,
      read_put_other] using start.lookupReg
  · rw [copied.registers .x21 rfl]
    simp [before, t62, t61, t60, t59, enterChild, prepared, Gpr.write, writeAdvance, read_put_other, read_put, scaled_slot]

  · simp [path, List.length_append, callLength]

end Discv5.CandidateInsert.RISCV64
