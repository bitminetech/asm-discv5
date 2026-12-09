import Proofs.Discv5CandidateInsertRISCV64ScanStart
import Proofs.Discv5CandidateFindRISCV64ProbeSetup

namespace Discv5.CandidateInsert.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.CandidateFind.RISCV64 (lowProduct scale_product)

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

def closerBit (p : Placement) (s : Machine) (i : Nat) : Address :=
  Discv5.Reference.Closer.compare (identifier (view p s) (node s))
    (identifier (view p s) (slot s i)) (identifier (view p s) (lookup s))

theorem lookup_id_valid {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) : (⟨lookup s, 32⟩ : Region).Valid := by
  have h := entry.lookupValid
  change (lookup s).toNat + 1848 ≤ 2^64 at h
  change (lookup s).toNat + 32 ≤ 2^64
  omega

theorem slot_id_valid {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) {i : Nat} (fit : i < capacity) : (⟨slot s i, 32⟩ : Region).Valid := by
  have h := slot_valid entry fit
  change (slot s i).toNat + 112 ≤ 2^64 at h
  change (slot s i).toNat + 32 ≤ 2^64
  omega

theorem lookup_id_inside {s : Machine} {a : Address}
    (inside : (⟨lookup s, 32⟩ : Region).Contains a) : (lookupLoan s).Contains a := by
  change (lookup s).toNat ≤ a.toNat ∧ a.toNat < (lookup s).toNat + 32 at inside
  change (lookup s).toNat ≤ a.toNat ∧ a.toNat < (lookup s).toNat + 1848
  omega

theorem slot_id_inside {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) {i : Nat} (fit : i < capacity) {a : Address}
    (inside : (⟨slot s i, 32⟩ : Region).Contains a) : (lookupLoan s).Contains a := by
  apply table_within_lookup entry
  apply slot_in_table entry fit
  change (slot s i).toNat ≤ a.toNat ∧ a.toNat < (slot s i).toNat + 32 at inside
  change (slot s i).toNat ≤ a.toNat ∧ a.toNat < (slot s i).toNat + 112
  omega

private theorem mul_effect (i : Nat) (within : i < capacity) :
    mult_to_bits_half lowProduct.signed_rs1 lowProduct.signed_rs2 (BitVec.ofNat 64 i)
      112#64 lowProduct.result_part = BitVec.ofNat 64 (i * 112) :=
  scale_product i within

theorem scaled_slot (s : Machine) (i : Nat) :
    (BitVec.ofNat 64 (i * 112) + lookup s) + 56#64 = slot s i := by
  rw [BitVec.add_comm (BitVec.ofNat 64 (i * 112)), BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (i * 112))]
  rw [show 56#64 = BitVec.ofNat 64 56 from rfl, ← BitVec.ofNat_add]
  rfl

theorem bitvec_count {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (BitVec.ofNat 64 (count p s s)).toNat = count p s s := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h := entry.countLimit
  change count p s s ≤ 16 at h
  omega

theorem bitvec_index {i : Nat} (fit : i ≤ capacity) : (BitVec.ofNat 64 i).toNat = i := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  change i ≤ 16 at fit
  omega

theorem closer_setup {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (start : ScanCursor p s base 29 i t) (more : i < count p s s) :
    ∃ trace u, Replay base (link s) t trace u ∧ ScanCursor p s base 36 i u ∧
      u.regs.get? .x10 = some (node s) ∧ u.regs.get? .x11 = some (slot s i) ∧
      u.regs.get? .x12 = some (lookup s) := by
  have fit : i < capacity := Nat.lt_of_lt_of_le more entry.countLimit
  let index := BitVec.ofNat 64 i
  let size := BitVec.ofNat 64 (count p s s)
  have branchTest : (if false then decide (index.toNat < size.toNat) else decide (size.toNat ≤ index.toNat)) = false := by
    change decide ((BitVec.ofNat 64 (count p s s)).toNat ≤ (BitVec.ofNat 64 i).toNat) = false
    rw [bitvec_count entry, bitvec_index (Nat.le_of_lt fit)]
    simp only [decide_eq_false_iff_not]
    omega
  let at30 := jumpTo t (sitePC base 30)
  obtain ⟨a, ca⟩ := start.cursor.orderAt (j := (30 : SiteIndex)) entry .x19 .x20 index size false false 32
    (by simpa [prepared, Gpr.read, read_put_other] using start.indexReg)
    (by simpa [prepared, Gpr.read, read_put_other] using start.countReg) rfl branchTest rfl
  obtain ⟨b, cb⟩ := ca.addAt (j := (31 : SiteIndex)) entry .x17 .zero 0 112 rfl rfl rfl
  obtain ⟨c, cc⟩ := cb.multiplyAt (j := (32 : SiteIndex)) entry .x11 .x19 .x17 index 112
    (by simpa [prepared, Gpr.read, Gpr.write, jumpTo, writeAdvance, read_put_other] using start.indexReg)
    (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]) rfl rfl
  obtain ⟨d, cd⟩ := cc.sumAt (j := (33 : SiteIndex)) entry .x11 .x11 .x9
    (BitVec.ofNat 64 (i * 112)) (lookup s)
    (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put, index, mul_effect i fit])
    (by simpa [prepared, Gpr.read, Gpr.write, jumpTo, writeAdvance, read_put_other] using start.lookupReg) rfl rfl
  obtain ⟨e, ce⟩ := cd.addAt (j := (34 : SiteIndex)) entry .x11 .x11
    (BitVec.ofNat 64 (i * 112) + lookup s) 56
    (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]) rfl rfl
  obtain ⟨f, cf⟩ := ce.moveAt (j := (35 : SiteIndex)) entry .x10 .x18 (node s)
    (by simpa [prepared, Gpr.read, Gpr.write, jumpTo, writeAdvance, read_put_other] using start.nodeReg) rfl rfl
  obtain ⟨g, cg⟩ := cf.moveAt (j := (36 : SiteIndex)) entry .x12 .x9 (lookup s)
    (by simpa [prepared, Gpr.read, Gpr.write, jumpTo, writeAdvance, read_put_other] using start.lookupReg) rfl rfl
  refine ⟨_, _, (((((a.append b).append c).append d).append e).append f).append g,
    ⟨cg, start.spills.same rfl, start.table.same rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simpa [prepared, Gpr.write, jumpTo, writeAdvance, read_put_other] using start.lookupReg
  · simpa [prepared, Gpr.write, jumpTo, writeAdvance, read_put_other] using start.nodeReg
  · simpa [prepared, Gpr.write, jumpTo, writeAdvance, read_put_other] using start.indexReg
  · simpa [prepared, Gpr.write, jumpTo, writeAdvance, read_put_other] using start.countReg
  · simp [prepared, Gpr.write, writeAdvance, read_put_other, read_put]
  · simp [prepared, Gpr.write, writeAdvance, read_put_other, read_put, scaled_slot]
  · simp [prepared, Gpr.write, writeAdvance, read_put_other, read_put]

private theorem linked_closer_result {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (table : KnownTable p s t) (frame : Frame p s t) (fit : i < capacity)
    (left : t.regs.get? .x10 = some (node s))
    (right : t.regs.get? .x11 = some (slot s i))
    (target : t.regs.get? .x12 = some (lookup s)) :
    Discv5.Requirements.Closer.RISCV64.referenceResult (view p t) t = closerBit p s i := by
  have leftId : identifier (view p t) (node s) = identifier (view p s) (node s) := by
    apply identifier_bytes.mpr
    intro j yes
    have inside := node_id_contains (offset_in_region (node_id_valid entry) yes)
    exact frame.inputByte entry (.inr (.inr (.inl inside))) (fun w => (entry.stableSeparate _ w).2.2 inside)
  have rightId : identifier (view p t) (slot s i) = identifier (view p s) (slot s i) := by
    apply identifier_bytes.mpr
    intro j yes
    exact table _ (slot_id_inside entry fit (offset_in_region (slot_id_valid entry fit) yes))
  have targetId : identifier (view p t) (lookup s) = identifier (view p s) (lookup s) := by
    apply identifier_bytes.mpr
    intro j yes
    exact table _ (lookup_id_inside (offset_in_region (lookup_id_valid entry) yes))
  simp only [Discv5.Requirements.Closer.RISCV64.referenceResult, Discv5.Model.Closer.RISCV64.left,
    Discv5.Model.Closer.RISCV64.right, Discv5.Model.Closer.RISCV64.target, left, right, target, Option.getD_some]
  change Discv5.Reference.Closer.compare (identifier (view p t) (node s))
    (identifier (view p t) (slot s i)) (identifier (view p t) (lookup s)) = _
  rw [leftId, rightId, targetId]
  rfl

theorem closer_call {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (checked : Checked) (start : ScanCursor p s base 29 i t)
    (more : i < count p s s) :
    ∃ trace u, Replay base (link s) t trace u ∧ ScanCursor p s base 37 i u ∧
      u.regs.get? .x10 = some (closerBit p s i) := by
  have fit : i < capacity := Nat.lt_of_lt_of_le more entry.countLimit
  obtain ⟨trace, atCall, setup, state, left, right, target⟩ := closer_setup entry start more
  let before := enterChild base 92 .closer atCall
  obtain ⟨edge, frame, pc, linkReg, mem⟩ := enter_child entry state.cursor.frame 36 .closer
    state.cursor.pc (-156) rfl rfl rfl (child_halfword entry .closer)
  have untouched (r : Register) (next : r ≠ .nextPC) (ra : r ≠ .x1) (pc : r ≠ .PC) :
      before.regs.get? r = atCall.regs.get? r :=
    (read_put_other _ _ _ _ pc).trans ((read_put_other _ _ _ _ ra).trans (read_put_other _ _ _ _ next))
  have sp : before.regs.get? .x2 = some (callerStack s).base :=
    (untouched .x2 (by decide) (by decide) (by decide)).trans state.cursor.stack
  have aligned : (callerStack s).base.toNat % 16 = 0 := by
    rw [stack_nat entry]
    have h := entry.stackBelow
    have a := entry.stackAligned
    omega
  have a0 : before.regs.get? .x10 = some (node s) :=
    (untouched .x10 (by decide) (by decide) (by decide)).trans left
  have a1 : before.regs.get? .x11 = some (slot s i) :=
    (untouched .x11 (by decide) (by decide) (by decide)).trans right
  have a2 : before.regs.get? .x12 = some (lookup s) :=
    (untouched .x12 (by decide) (by decide) (by decide)).trans target
  have grant := closer_entry entry frame pc a0 a1 a2 linkReg ⟨_, sp, aligned⟩
    (node_id_valid entry) (slot_id_valid entry fit) (lookup_id_valid entry)
    (fun _ inside => inside.elim (fun yes => .inr (.inr (.inl (node_id_contains yes))))
      (fun other => .inr (.inr (.inr (.inl (other.elim (slot_id_inside entry fit) lookup_id_inside))))))
  obtain ⟨u, callTrace, run, done⟩ := child_terminates (base := base) checked .closer p grant
  have linkValue : link before = resumePC base 92 := by
    unfold link
    rw [show before.regs.get? .x1 = some (resumePC base 92) from linkReg]
    rfl
  change u.regs.get? .PC = some (link before) at done
  rw [linkValue] at done
  have nonstop : childPC base .closer ≠ link s := by
    intro same
    apply entry.linkOutside
    rw [← same]
    refine ⟨childCode base .closer, child_code_listed base .closer, ?_⟩
    change (childPC base .closer).toNat ≤ (childPC base .closer).toNat ∧
      (childPC base .closer).toNat < (childPC base .closer).toNat + 60
    omega
  have step : Replay base (link s) before callTrace u := by
    have joined := Replay.child .closer 92 (by decide +kernel) pc nonstop linkReg run done (.done u)
    simpa only [List.append_nil] using joined
  obtain ⟨returned, kept⟩ := closer_returns checked grant run
  have known : KnownTable p s before := state.table.same mem
  refine ⟨_, u, (setup.append edge).append step,
    ⟨⟨frame_closer frame kept, done, (kept.registers .x2 rfl).trans sp⟩,
      state.spills.same (kept.memory.trans mem), known.same kept.memory, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (kept.registers .x9 rfl).trans ((untouched .x9 (by decide) (by decide) (by decide)).trans state.lookupReg)
  · exact (kept.registers .x18 rfl).trans ((untouched .x18 (by decide) (by decide) (by decide)).trans state.nodeReg)
  · exact (kept.registers .x19 rfl).trans ((untouched .x19 (by decide) (by decide) (by decide)).trans state.indexReg)
  · exact (kept.registers .x20 rfl).trans ((untouched .x20 (by decide) (by decide) (by decide)).trans state.countReg)
  · change u.regs.get? .x10 = some (Discv5.Requirements.Closer.RISCV64.referenceResult (view p before) before) at returned
    rw [linked_closer_result entry known frame fit a0 a1 a2] at returned
    exact returned


theorem closer_setup_count {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (start : ScanCursor p s base 29 i t) (more : i < count p s s) :
    ∃ trace u, Replay base (link s) t trace u ∧ ScanCursor p s base 36 i u ∧
      u.regs.get? .x10 = some (node s) ∧ u.regs.get? .x11 = some (slot s i) ∧
      u.regs.get? .x12 = some (lookup s) ∧ trace.length = 7 := by
  have fit : i < capacity := Nat.lt_of_lt_of_le more entry.countLimit
  let index := BitVec.ofNat 64 i
  let size := BitVec.ofNat 64 (count p s s)
  have branchTest : (if false then decide (index.toNat < size.toNat) else decide (size.toNat ≤ index.toNat)) = false := by
    change decide ((BitVec.ofNat 64 (count p s s)).toNat ≤ (BitVec.ofNat 64 i).toNat) = false
    rw [bitvec_count entry, bitvec_index (Nat.le_of_lt fit)]
    simp only [decide_eq_false_iff_not]
    omega
  let at30 := jumpTo t (sitePC base 30)
  obtain ⟨a, ca⟩ := start.cursor.orderAt (j := (30 : SiteIndex)) entry .x19 .x20 index size false false 32
    (by simpa [prepared, Gpr.read, read_put_other] using start.indexReg)
    (by simpa [prepared, Gpr.read, read_put_other] using start.countReg) rfl branchTest rfl
  obtain ⟨b, cb⟩ := ca.addAt (j := (31 : SiteIndex)) entry .x17 .zero 0 112 rfl rfl rfl
  obtain ⟨c, cc⟩ := cb.multiplyAt (j := (32 : SiteIndex)) entry .x11 .x19 .x17 index 112
    (by simpa [prepared, Gpr.read, Gpr.write, jumpTo, writeAdvance, read_put_other] using start.indexReg)
    (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]) rfl rfl
  obtain ⟨d, cd⟩ := cc.sumAt (j := (33 : SiteIndex)) entry .x11 .x11 .x9
    (BitVec.ofNat 64 (i * 112)) (lookup s)
    (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put, index, mul_effect i fit])
    (by simpa [prepared, Gpr.read, Gpr.write, jumpTo, writeAdvance, read_put_other] using start.lookupReg) rfl rfl
  obtain ⟨e, ce⟩ := cd.addAt (j := (34 : SiteIndex)) entry .x11 .x11
    (BitVec.ofNat 64 (i * 112) + lookup s) 56
    (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]) rfl rfl
  obtain ⟨f, cf⟩ := ce.moveAt (j := (35 : SiteIndex)) entry .x10 .x18 (node s)
    (by simpa [prepared, Gpr.read, Gpr.write, jumpTo, writeAdvance, read_put_other] using start.nodeReg) rfl rfl
  obtain ⟨g, cg⟩ := cf.moveAt (j := (36 : SiteIndex)) entry .x12 .x9 (lookup s)
    (by simpa [prepared, Gpr.read, Gpr.write, jumpTo, writeAdvance, read_put_other] using start.lookupReg) rfl rfl
  refine ⟨_, _, (((((a.append b).append c).append d).append e).append f).append g,
    ⟨cg, start.spills.same rfl, start.table.same rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simpa [prepared, Gpr.write, jumpTo, writeAdvance, read_put_other] using start.lookupReg
  · simpa [prepared, Gpr.write, jumpTo, writeAdvance, read_put_other] using start.nodeReg
  · simpa [prepared, Gpr.write, jumpTo, writeAdvance, read_put_other] using start.indexReg
  · simpa [prepared, Gpr.write, jumpTo, writeAdvance, read_put_other] using start.countReg
  · simp [prepared, Gpr.write, writeAdvance, read_put_other, read_put]
  · simp [prepared, Gpr.write, writeAdvance, read_put_other, read_put, scaled_slot]
  · simp [prepared, Gpr.write, writeAdvance, read_put_other, read_put]

  · simp [List.length_append]

theorem closer_call_bound {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (checked : Checked) (start : ScanCursor p s base 29 i t)
    (more : i < count p s s) :
    ∃ trace u, Replay base (link s) t trace u ∧ ScanCursor p s base 37 i u ∧
      u.regs.get? .x10 = some (closerBit p s i) ∧ trace.length ≤ 395 := by
  have fit : i < capacity := Nat.lt_of_lt_of_le more entry.countLimit
  obtain ⟨trace, atCall, setup, state, left, right, target, setupLength⟩ := closer_setup_count entry start more
  let before := enterChild base 92 .closer atCall
  obtain ⟨edge, frame, pc, linkReg, mem⟩ := enter_child entry state.cursor.frame 36 .closer
    state.cursor.pc (-156) rfl rfl rfl (child_halfword entry .closer)
  have untouched (r : Register) (next : r ≠ .nextPC) (ra : r ≠ .x1) (pc : r ≠ .PC) :
      before.regs.get? r = atCall.regs.get? r :=
    (read_put_other _ _ _ _ pc).trans ((read_put_other _ _ _ _ ra).trans (read_put_other _ _ _ _ next))
  have sp : before.regs.get? .x2 = some (callerStack s).base :=
    (untouched .x2 (by decide) (by decide) (by decide)).trans state.cursor.stack
  have aligned : (callerStack s).base.toNat % 16 = 0 := by
    rw [stack_nat entry]
    have h := entry.stackBelow
    have a := entry.stackAligned
    omega
  have a0 : before.regs.get? .x10 = some (node s) :=
    (untouched .x10 (by decide) (by decide) (by decide)).trans left
  have a1 : before.regs.get? .x11 = some (slot s i) :=
    (untouched .x11 (by decide) (by decide) (by decide)).trans right
  have a2 : before.regs.get? .x12 = some (lookup s) :=
    (untouched .x12 (by decide) (by decide) (by decide)).trans target
  have grant := closer_entry entry frame pc a0 a1 a2 linkReg ⟨_, sp, aligned⟩
    (node_id_valid entry) (slot_id_valid entry fit) (lookup_id_valid entry)
    (fun _ inside => inside.elim (fun yes => .inr (.inr (.inl (node_id_contains yes))))
      (fun other => .inr (.inr (.inr (.inl (other.elim (slot_id_inside entry fit) lookup_id_inside))))))
  obtain ⟨u, callTrace, run, done⟩ := child_terminates (base := base) checked .closer p grant
  have childBound : callTrace.length ≤ 387 := by
    cases run with
    | closer call =>
      have limit := (checked.closer.termination (view p before) before grant).2 u _ call.1
      simpa using limit
  have linkValue : link before = resumePC base 92 := by
    unfold link
    rw [show before.regs.get? .x1 = some (resumePC base 92) from linkReg]
    rfl
  change u.regs.get? .PC = some (link before) at done
  rw [linkValue] at done
  have nonstop : childPC base .closer ≠ link s := by
    intro same
    apply entry.linkOutside
    rw [← same]
    refine ⟨childCode base .closer, child_code_listed base .closer, ?_⟩
    change (childPC base .closer).toNat ≤ (childPC base .closer).toNat ∧
      (childPC base .closer).toNat < (childPC base .closer).toNat + 60
    omega
  have step : Replay base (link s) before callTrace u := by
    have joined := Replay.child .closer 92 (by decide +kernel) pc nonstop linkReg run done (.done u)
    simpa only [List.append_nil] using joined
  obtain ⟨returned, kept⟩ := closer_returns checked grant run
  have known : KnownTable p s before := state.table.same mem
  refine ⟨_, u, (setup.append edge).append step,
    ⟨⟨frame_closer frame kept, done, (kept.registers .x2 rfl).trans sp⟩,
      state.spills.same (kept.memory.trans mem), known.same kept.memory, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (kept.registers .x9 rfl).trans ((untouched .x9 (by decide) (by decide) (by decide)).trans state.lookupReg)
  · exact (kept.registers .x18 rfl).trans ((untouched .x18 (by decide) (by decide) (by decide)).trans state.nodeReg)
  · exact (kept.registers .x19 rfl).trans ((untouched .x19 (by decide) (by decide) (by decide)).trans state.indexReg)
  · exact (kept.registers .x20 rfl).trans ((untouched .x20 (by decide) (by decide) (by decide)).trans state.countReg)
  · change u.regs.get? .x10 = some (Discv5.Requirements.Closer.RISCV64.referenceResult (view p before) before) at returned
    rw [linked_closer_result entry known frame fit a0 a1 a2] at returned
    exact returned

  · simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero, setupLength]
    omega

end Discv5.CandidateInsert.RISCV64
