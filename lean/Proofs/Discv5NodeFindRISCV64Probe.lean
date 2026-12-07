import Proofs.Discv5NodeFindRISCV64Call
import Proofs.Discv5NodeFindRISCV64Control

namespace Discv5.NodeFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

def probeTrace (p : Placement) (s : Machine) (base : Address) (index : Nat) : List Access :=
  let slot := slotAddress (table p s) index
  [event base 21 (slot + 104#64), event base 22] ++
    if (slotData p s index).marker != 0#8 then
      [event base 23, event base 24, event base 25, event base 26] ++
        compareEvents base (slot + 0#64) (needle s) ++ [event base 27]
    else []

private theorem bool_eq_true (b : Bool) : (b == true) = b := by cases b <;> rfl


private theorem eq_or_zero (a b : Nat → BitVec 8) :
    (Discv5.Reference.byteEqual a b 32 == 0#64) = !(Discv5.Reference.byteEqual a b 32 == 1#64) := by
  unfold Discv5.Reference.byteEqual
  split <;> rfl

theorem probe {p : Placement} {initial s : Machine} {base : Address}
    (callee : CheckedCompare) (entry : Entry p initial base) {index count : Nat}
    (listed : index < slotCount) (ready : LoopState p initial base 21 s index count) :
    ∃ t, Replay base (link initial) s
      (probeTrace p initial base index ++
        if qualifies (request p initial) (slotData p initial index) then [event base 28, event base 29] else []) t ∧
      (if qualifies (request p initial) (slotData p initial index) then
        Cursor p initial base 34 t ∧ t.regs.get? .x10 = some (slotAddress (table p initial) index)
       else LoopState p initial base 30 t index count) := by
  let slot := slotAddress (table p initial) index
  let marker := (slotData p initial index).marker
  let checked := writeAdvance base 21 s .x5 (marker.zeroExtend 64) (sitePC base 22)
  obtain ⟨h21, c22⟩ := markerAt entry ready.cursor listed ready.slot
  have data : Gpr.read (prepared base 22 checked) .x5 = some (marker.zeroExtend 64) := by
    simp (config := {decide := true}) only [checked, prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]
  by_cases free : marker = 0#8
  · have test : ((marker.zeroExtend 64 == 0#64) == true) = true := by rw [free]; rfl
    obtain ⟨h22, c30⟩ := c22.branchAt (j := 30) entry .x5 _ true true 22 data rfl test rfl
    have inactive : ((slotData p initial index).marker != 0#8) = false := by
      change (marker != 0#8) = false
      rw [free]
      rfl
    have reject : qualifies (request p initial) (slotData p initial index) = false := by
      change (((slotData p initial index).marker != 0#8) && _) = false
      rw [inactive]
      rfl
    refine ⟨jumpTo checked (sitePC base 30), ?_, ?_⟩
    · simpa only [probeTrace, inactive, Bool.false_eq_true, if_false, List.append_nil, reject] using (h21.append h22).raw
    · rw [reject]
      refine ⟨c30, ?_, ?_, ?_⟩
      · simpa (config := {decide := true}) only [jumpTo, checked, writeAdvance, prepared, Gpr.write, read_put_other] using ready.needle
      · simpa (config := {decide := true}) only [jumpTo, checked, writeAdvance, prepared, Gpr.write, read_put_other] using ready.slot
      · simpa (config := {decide := true}) only [jumpTo, checked, writeAdvance, prepared, Gpr.write, read_put_other] using ready.count
  · have test : ((marker.zeroExtend 64 == 0#64) == true) = false := by
      rw [bool_eq_true]

      change (marker.zeroExtend 64 == 0#64) = false
      apply beq_eq_false_iff_ne.mpr
      intro eq
      apply free
      have h := congrArg (BitVec.setWidth 8) eq
      change (marker.setWidth 64).setWidth 8 = (0#64).setWidth 8 at h
      rwa [BitVec.setWidth_setWidth (by decide : ¬ (64 < 8 ∧ 64 < 8)), BitVec.setWidth_eq, BitVec.setWidth_zero] at h
    have active : ((slotData p initial index).marker != 0#8) = true := by
      change (marker != 0#8) = true
      simp [free]
    obtain ⟨h22, c23⟩ := c22.branchAt (j := 23) entry .x5 _ true false 22 data rfl test rfl
    let u := jumpTo checked (sitePC base 23)
    have slotAt : Gpr.read (prepared base 23 u) .x18 = some slot := by
      simpa (config := {decide := true}) only [Gpr.read, u, jumpTo, checked, writeAdvance, prepared, Gpr.write, read_put_other] using ready.slot
    obtain ⟨h23, c24⟩ := c23.sumAt (j := 24) entry .x10 .zero .x18 0 slot rfl slotAt rfl rfl
    have needleAt : Gpr.read (prepared base 24 (writeAdvance base 23 u .x10 (0#64 + slot) (sitePC base 24)))
        .x9 = some (needle initial) := by
      simpa (config := {decide := true}) only [Gpr.read, u, jumpTo, checked, writeAdvance, prepared, Gpr.write, read_put_other] using ready.needle
    obtain ⟨h24, c25⟩ := c24.sumAt (j := 25) entry .x11 .zero .x9 0 (needle initial) rfl needleAt rfl rfl
    obtain ⟨h25, c26⟩ := c25.addAt (j := 26) entry .x12 .zero 0 32 rfl rfl rfl
    obtain ⟨v, called, c27, result, keepNeedle, keepSlot, keepCount⟩ :=
      invoke_compare callee entry c26 index listed
        (by simp (config := {decide := true}) only [Gpr.write, writeAdvance, prepared, read_put_other, read_put]
            change some (0#64 + slot) = some (slot + 0#64)
            rw [BitVec.zero_add, BitVec.add_zero])
        (by simp (config := {decide := true}) only [Gpr.write, writeAdvance, prepared, read_put_other, read_put]
            change some (0#64 + needle initial) = some (needle initial)
            rw [BitVec.zero_add])
        (by simp (config := {decide := true}) only [Gpr.write, writeAdvance, prepared, read_put_other, read_put])
    have input : v.regs.get? .x9 = some (needle initial) := keepNeedle.trans (by
      simpa (config := {decide := true}) only [u, jumpTo, checked, Gpr.write, writeAdvance, prepared, read_put_other] using ready.needle)
    have address : v.regs.get? .x18 = some slot := keepSlot.trans (by
      simpa (config := {decide := true}) only [u, jumpTo, checked, Gpr.write, writeAdvance, prepared, read_put_other] using ready.slot)
    have remaining : v.regs.get? .x19 = some (BitVec.ofNat 64 count) := keepCount.trans (by
      simpa (config := {decide := true}) only [u, jumpTo, checked, Gpr.write, writeAdvance, prepared, read_put_other] using ready.count)
    let resultValue := Discv5.Reference.byteEqual (slotData p initial index).identifier (request p initial) 32
    have cmp : Gpr.read (prepared base 27 v) .x10 = some resultValue :=
      (read_put_other _ _ _ _ (by decide)).trans result
    have hit : ((resultValue == 0#64) == true) = !(qualifies (request p initial) (slotData p initial index)) := by
      rw [bool_eq_true]

      change (resultValue == 0#64) = !(((slotData p initial index).marker != 0#8) && _)
      rw [active]
      exact eq_or_zero _ _
    have before := (h21.append (h22.append (h23.append (h24.append h25)))).raw.append called
    cases q : qualifies (request p initial) (slotData p initial index)
    · obtain ⟨h27, c30⟩ := c27.branchAt (j := 30) entry .x10 resultValue true true 6 cmp rfl
        (hit.trans (congrArg Bool.not q)) rfl
      refine ⟨jumpTo v (sitePC base 30), ?_, ⟨c30, ?_, ?_, ?_⟩⟩
      · simpa only [probeTrace, active, q, Bool.true_eq, Bool.false_eq_true, if_true, if_false,
          List.append_nil, List.append_assoc, List.cons_append, List.nil_append] using before.append h27.raw
      · simpa (config := {decide := true}) only [jumpTo, read_put_other] using input
      · simpa (config := {decide := true}) only [jumpTo, read_put_other] using address
      · simpa (config := {decide := true}) only [jumpTo, read_put_other] using remaining
    · obtain ⟨h27, c28⟩ := c27.branchAt (j := 28) entry .x10 resultValue true false 6 cmp rfl
        (hit.trans (congrArg Bool.not q)) rfl
      have reg : Gpr.read (prepared base 28 (jumpTo v (sitePC base 28))) .x18 = some slot := by
        simpa (config := {decide := true}) only [Gpr.read, prepared, jumpTo, read_put_other] using address
      obtain ⟨h28, c29⟩ := c28.sumAt (j := 29) entry .x10 .zero .x18 0 slot rfl reg rfl rfl
      obtain ⟨h29, c34⟩ := c29.jumpAt (j := 34) entry 14 rfl rfl
      let picked := writeAdvance base 28 (jumpTo v (sitePC base 28)) .x10 (0#64 + slot) (sitePC base 29)
      refine ⟨jumpTo picked (sitePC base 34), ?_, ⟨c34, ?_⟩⟩
      · simpa only [probeTrace, active, q, Bool.true_eq, if_true, List.append_assoc, List.cons_append,
          List.nil_append] using before.append (h27.append (h28.append h29)).raw
      · simp (config := {decide := true}) only [jumpTo, picked, writeAdvance, Gpr.write, read_put_other,
          read_put, BitVec.zero_add, slot]

end Discv5.NodeFind.RISCV64
