import Proofs.Discv5SessionFindRISCV64Call

namespace Discv5.SessionFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

def fieldResult (p : Placement) (s : Machine) (index : Nat) (ep : Bool) : Address :=
  Discv5.Reference.byteEqual (slotBytes p s index ep) (inputBytes p s ep) 32

def fieldMatches (p : Placement) (s : Machine) (index : Nat) (ep : Bool) : Bool :=
  fieldResult p s index ep == 1#64

def probeFieldTrace (p : Placement) (s : Machine) (base : Address) (index : Nat) (ep : Bool) : List Access :=
  (if ep then [event base 29, event base 30, event base 31] else [event base 24, event base 25, event base 26]) ++
    (event base (compareSite ep) ::
      compareEvents base (slotAddress (table p s) index + fieldOffset ep) (peer s ep)) ++
    [event base (afterCompare ep)]

def probeTrace (p : Placement) (s : Machine) (base : Address) (index : Nat) : List Access :=
  [event base 22 (slotAddress (table p s) index + 64#64), event base 23] ++
    if (slotData p s index).marker != 0#64 then
      probeFieldTrace p s base index false ++
        if fieldMatches p s index false then probeFieldTrace p s base index true else []
    else []

theorem qualifies_eq (p : Placement) (s : Machine) (index : Nat) :
    qualifies (request p s) (endpointBytes p s) (slotData p s index) =
      (((slotData p s index).marker != 0#64) && fieldMatches p s index false && fieldMatches p s index true) :=
  rfl

private theorem unchanged_branch {p : Placement} {initial s : Machine} {base : Address}
    {i j : Fin 55} {index count : Nat} (old : LoopState p initial base i s index count)
    (next : Cursor p initial base j (jumpTo s (sitePC base j))) :
    LoopState p initial base j (jumpTo s (sitePC base j)) index count := by
  refine ⟨next, ?_, ?_, ?_, ?_⟩
  · simpa (config := {decide := true}) only [jumpTo, read_put_other] using old.needle
  · simpa (config := {decide := true}) only [jumpTo, read_put_other] using old.endpoint
  · simpa (config := {decide := true}) only [jumpTo, read_put_other] using old.slot
  · simpa (config := {decide := true}) only [jumpTo, read_put_other] using old.count

private theorem zero_test (p : Placement) (s : Machine) (i : Nat) (ep : Bool) :
    ((fieldResult p s i ep == 0#64) == true) = !(fieldMatches p s i ep) := by
  unfold fieldMatches fieldResult Discv5.Reference.byteEqual
  split <;> rfl

private theorem compare_input {p : Placement} {initial s : Machine} {base : Address} {index count : Nat}
    (entry : Entry p initial base) (ep : Bool)
    (ready : LoopState p initial base (if ep then 29 else 24) s index count) :
    ∃ t, BodyReplay base (link initial) s
      (if ep then [event base 29, event base 30, event base 31] else [event base 24, event base 25, event base 26]) t ∧
      LoopState p initial base (compareSite ep) t index count ∧
      t.regs.get? .x10 = some (slotAddress (table p initial) index + fieldOffset ep) ∧
      t.regs.get? .x11 = some (peer initial ep) ∧ t.regs.get? .x12 = some 32#64 := by
  let slot := slotAddress (table p initial) index
  cases ep
  · have ptr : Gpr.read (prepared base 24 s) .x19 = some slot :=
      (read_put_other _ _ _ _ (by decide)).trans ready.slot
    obtain ⟨a, c⟩ := ready.cursor.sumAt (j := 25) entry .x10 .zero .x19 0 slot rfl ptr rfl rfl
    have needlePtr : Gpr.read (prepared base 25 (writeAdvance base 24 s .x10 (0#64 + slot) (sitePC base 25)))
        .x9 = some (needle initial) := by
      simpa (config := {decide := true}) only [Gpr.read, prepared, writeAdvance, Gpr.write, read_put_other] using ready.needle
    obtain ⟨b, d⟩ := c.sumAt (j := 26) entry .x11 .zero .x9 0 (needle initial) rfl needlePtr rfl rfl
    obtain ⟨h, f⟩ := d.addAt (j := 27) entry .x12 .zero 0 32 rfl rfl rfl
    refine ⟨_, a.append (b.append h), ⟨f, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    all_goals
      simp (config := {decide := true}) only [prepared, writeAdvance, Gpr.write, read_put_other, read_put,
        ready.needle, ready.endpoint, ready.slot, ready.count, BitVec.zero_add, BitVec.add_zero, slot, fieldOffset, peer, Bool.false_eq_true, if_false]
    · change some (0#64 + slot) = some slot
      rw [BitVec.zero_add]
    · change some (0#64 + needle initial) = some (needle initial)
      rw [BitVec.zero_add]
  · have ptr : Gpr.read (prepared base 29 s) .x19 = some slot :=
      (read_put_other _ _ _ _ (by decide)).trans ready.slot
    obtain ⟨a, c⟩ := ready.cursor.addAt (j := 30) entry .x10 .x19 slot 32 ptr rfl rfl
    have epPtr : Gpr.read (prepared base 30 (writeAdvance base 29 s .x10 (slot + 32#64) (sitePC base 30)))
        .x18 = some (endpoint initial) := by
      simpa (config := {decide := true}) only [Gpr.read, prepared, writeAdvance, Gpr.write, read_put_other] using ready.endpoint
    obtain ⟨b, d⟩ := c.sumAt (j := 31) entry .x11 .zero .x18 0 (endpoint initial) rfl epPtr rfl rfl
    obtain ⟨h, f⟩ := d.addAt (j := 32) entry .x12 .zero 0 32 rfl rfl rfl
    refine ⟨_, a.append (b.append h), ⟨f, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    all_goals
      simp (config := {decide := true}) only [prepared, writeAdvance, Gpr.write, read_put_other, read_put,
        ready.needle, ready.endpoint, ready.slot, ready.count, BitVec.zero_add, slot, fieldOffset, peer, Bool.true_eq, if_true]
    · rfl
    · change some (0#64 + endpoint initial) = some (endpoint initial)
      rw [BitVec.zero_add]

theorem probe_field {p : Placement} {initial s : Machine} {base : Address} {index count : Nat}
    (callee : CheckedCompare) (entry : Entry p initial base) (ep : Bool) (listed : index < slotCount)
    (ready : LoopState p initial base (if ep then 29 else 24) s index count) :
    ∃ t, Replay base (link initial) s (probeFieldTrace p initial base index ep) t ∧
      LoopState p initial base (if fieldMatches p initial index ep then (if ep then 34 else 29) else 36)
        t index count := by
  obtain ⟨u, setup, args, left, right, size⟩ := compare_input entry ep ready
  obtain ⟨v, called, ret, result, needle, endpoint, slot, count⟩ :=
    invoke_compare callee entry ep args.cursor index listed left right size
  have keeps : LoopState p initial base (afterCompare ep) v index _ :=
    ⟨ret, needle.trans args.needle, endpoint.trans args.endpoint, slot.trans args.slot, count.trans args.count⟩
  have cmp : Gpr.read (prepared base (afterCompare ep) v) .x10 = some (fieldResult p initial index ep) :=
    (read_put_other _ _ _ _ (by decide)).trans result
  have test := zero_test p initial index ep
  have before := setup.raw.append called
  cases ep
  · cases hit : fieldMatches p initial index false
    · obtain ⟨step, next⟩ := ret.branchAt (j := 36) entry .x10 _ true true 22 cmp rfl (test.trans (congrArg Bool.not hit)) rfl
      exact ⟨_, by simpa only [probeFieldTrace, Bool.false_eq_true, if_false] using before.append step.raw,
        by simpa only [hit, Bool.false_eq_true, if_false] using unchanged_branch keeps next⟩
    · obtain ⟨step, next⟩ := ret.branchAt (j := 29) entry .x10 _ true false 22 cmp rfl (test.trans (congrArg Bool.not hit)) rfl
      exact ⟨_, by simpa only [probeFieldTrace, Bool.false_eq_true, if_false] using before.append step.raw,
        by simpa only [hit, Bool.true_eq, Bool.false_eq_true, if_true, if_false] using unchanged_branch keeps next⟩
  · cases hit : fieldMatches p initial index true
    · obtain ⟨step, next⟩ := ret.branchAt (j := 36) entry .x10 _ true true 6 cmp rfl (test.trans (congrArg Bool.not hit)) rfl
      exact ⟨_, by simpa only [probeFieldTrace, Bool.true_eq, if_true] using before.append step.raw,
        by simpa only [hit, Bool.false_eq_true, if_false] using unchanged_branch keeps next⟩
    · obtain ⟨step, next⟩ := ret.branchAt (j := 34) entry .x10 _ true false 6 cmp rfl (test.trans (congrArg Bool.not hit)) rfl
      exact ⟨_, by simpa only [probeFieldTrace, Bool.true_eq, if_true] using before.append step.raw,
        by simpa only [hit, Bool.true_eq, if_true] using unchanged_branch keeps next⟩

theorem probe {p : Placement} {initial s : Machine} {base : Address}
    (callee : CheckedCompare) (entry : Entry p initial base) {index count : Nat}
    (listed : index < slotCount) (ready : LoopState p initial base 22 s index count) :
    ∃ t, Replay base (link initial) s
      (probeTrace p initial base index ++
        if qualifies (request p initial) (endpointBytes p initial) (slotData p initial index)
        then [event base 34, event base 35] else []) t ∧
      (if qualifies (request p initial) (endpointBytes p initial) (slotData p initial index) then
        Cursor p initial base 40 t ∧ t.regs.get? .x10 = some (slotAddress (table p initial) index)
       else LoopState p initial base 36 t index count) := by
  let slot := slotAddress (table p initial) index
  let marker := (slotData p initial index).marker
  let checked := writeAdvance base 22 s .x5 marker (sitePC base 23)
  obtain ⟨loaded, c23⟩ := markerAt entry ready.cursor listed ready.slot
  have data : Gpr.read (prepared base 23 checked) .x5 = some marker := by
    simp (config := {decide := true}) only [checked, prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]
  have lp : LoopState p initial base 23 checked index count := by
    refine ⟨c23, ?_, ?_, ?_, ?_⟩
    all_goals
      simp (config := {decide := true}) only [checked, writeAdvance, Gpr.write, prepared, read_put_other,
        ready.needle, ready.endpoint, ready.slot, ready.count]
  by_cases free : marker = 0#64
  · have test : ((marker == 0#64) == true) = true := by rw [free]; rfl
    obtain ⟨branched, next⟩ := c23.branchAt (j := 36) entry .x5 marker true true 38 data rfl test rfl
    have inactive : ((slotData p initial index).marker != 0#64) = false := by
      change (marker != 0#64) = false
      rw [free]
      rfl
    rw [qualifies_eq, inactive]
    exact ⟨_, by simpa only [probeTrace, inactive, Bool.false_and, Bool.false_eq_true, if_false, List.append_nil]
      using (loaded.append branched).raw, unchanged_branch lp next⟩
  · have test : ((marker == 0#64) == true) = false := by
      have h := beq_eq_false_iff_ne.mpr free
      rw [h]
      rfl
    have active : ((slotData p initial index).marker != 0#64) = true := by
      change (marker != 0#64) = true
      simp [free]
    obtain ⟨branched, next⟩ := c23.branchAt (j := 24) entry .x5 marker true false 38 data rfl test rfl
    obtain ⟨u, idRun, checkedId⟩ := probe_field callee entry false listed (unchanged_branch lp next)
    have initialRun := (loaded.append branched).raw.append idRun
    rw [qualifies_eq, active]
    cases idHit : fieldMatches p initial index false
    · rw [idHit] at checkedId
      simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, if_false]
      exact ⟨u, by simpa only [probeTrace, active, idHit, Bool.true_eq, if_true, Bool.false_eq_true, if_false,
        Bool.true_and, Bool.false_and, List.append_nil, List.append_assoc] using initialRun, checkedId⟩
    · rw [idHit] at checkedId
      obtain ⟨v, epRun, checkedEp⟩ := probe_field callee entry true listed checkedId
      have before := initialRun.append epRun
      cases epHit : fieldMatches p initial index true
      · rw [epHit] at checkedEp
        simp only [Bool.true_and, Bool.false_eq_true, if_false]
        exact ⟨v, by simpa only [probeTrace, active, idHit, Bool.true_eq, if_true, Bool.false_eq_true, if_false,
          Bool.true_and, List.append_nil, List.append_assoc] using before, checkedEp⟩
      · rw [epHit] at checkedEp
        simp only [Bool.true_and, Bool.true_eq, if_true]
        have ptr : Gpr.read (prepared base 34 v) .x19 = some slot :=
          (read_put_other _ _ _ _ (by decide)).trans checkedEp.slot
        obtain ⟨picked, c35⟩ := checkedEp.cursor.sumAt (j := 35) entry .x10 .zero .x19 0 slot rfl ptr rfl rfl
        obtain ⟨jumped, c40⟩ := c35.jumpAt (j := 40) entry 14 rfl rfl
        refine ⟨_, ?_, c40, ?_⟩
        · simpa only [probeTrace, active, idHit, Bool.true_eq, Bool.true_and, if_true, List.append_assoc]
            using before.append (picked.append jumped).raw
        · simp (config := {decide := true}) only [jumpTo, writeAdvance, Gpr.write, read_put_other, read_put,
            BitVec.zero_add, slot]
          change some (0#64 + slot) = some slot
          rw [BitVec.zero_add]

end Discv5.SessionFind.RISCV64
