import Proofs.Discv5ChallengeFindRISCV64Call
import Proofs.Discv5ChallengeFindRISCV64Prepare

namespace Discv5.ChallengeFind.RISCV64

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
  (if ep then [event base 37, event base 38, event base 39] else [event base 32, event base 33, event base 34]) ++
    (event base (compareSite ep) ::
      compareEvents base (slotAddress (table p s) index + fieldOffset ep) (peer s ep)) ++
    [event base (afterCompare ep)]

private theorem unchanged_branch {p : Placement} {initial s : Machine} {base : Address}
    {i j : Fin 76} {index count : Nat} (old : LoopState p initial base i s index count)
    (next : Cursor p initial base j (jumpTo s (sitePC base j))) :
    LoopState p initial base j (jumpTo s (sitePC base j)) index count := by
  refine ⟨next, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa (config := {decide := true}) only [jumpTo, read_put_other] using old.needle
  · simpa (config := {decide := true}) only [jumpTo, read_put_other] using old.endpoint
  · simpa (config := {decide := true}) only [jumpTo, read_put_other] using old.slot
  · simpa (config := {decide := true}) only [jumpTo, read_put_other] using old.count
  · simpa (config := {decide := true}) only [jumpTo, read_put_other] using old.clock
  · simpa (config := {decide := true}) only [jumpTo, read_put_other] using old.fallback

private theorem zero_test (p : Placement) (s : Machine) (i : Nat) (ep : Bool) :
    ((fieldResult p s i ep == 0#64) == true) = !(fieldMatches p s i ep) := by
  unfold fieldMatches fieldResult Discv5.Reference.byteEqual
  split <;> rfl

private theorem compare_input {p : Placement} {initial s : Machine} {base : Address} {index count : Nat}
    (entry : Entry p initial base) (ep : Bool)
    (ready : LoopState p initial base (if ep then 37 else 32) s index count) :
    ∃ t, BodyReplay base (link initial) s
      (if ep then [event base 37, event base 38, event base 39] else [event base 32, event base 33, event base 34]) t ∧
      LoopState p initial base (compareSite ep) t index count ∧
      t.regs.get? .x10 = some (slotAddress (table p initial) index + fieldOffset ep) ∧
      t.regs.get? .x11 = some (peer initial ep) ∧ t.regs.get? .x12 = some 32#64 ∧
      t.regs.get? .x22 = s.regs.get? .x22 ∧ t.mem = s.mem := by
  let slot := slotAddress (table p initial) index
  cases ep
  · have ptr : Gpr.read (prepared base 32 s) .x20 = some slot :=
      (read_put_other _ _ _ _ (by decide)).trans ready.slot
    obtain ⟨a, c⟩ := ready.cursor.sumAt (j := 33) entry .x10 .zero .x20 0 slot rfl ptr rfl rfl
    have needlePtr : Gpr.read (prepared base 33 (writeAdvance base 32 s .x10 (0#64 + slot) (sitePC base 33)))
        .x9 = some (needle initial) := by
      simpa (config := {decide := true}) only [Gpr.read, prepared, writeAdvance, Gpr.write, read_put_other] using ready.needle
    obtain ⟨b, d⟩ := c.sumAt (j := 34) entry .x11 .zero .x9 0 (needle initial) rfl needlePtr rfl rfl
    obtain ⟨h, f⟩ := d.addAt (j := 35) entry .x12 .zero 0 32 rfl rfl rfl
    refine ⟨_, a.append (b.append h), ⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, rfl⟩
    all_goals
      simp (config := {decide := true}) only [prepared, writeAdvance, Gpr.write, read_put_other, read_put,
        ready.needle, ready.endpoint, ready.slot, ready.count, ready.clock, ready.fallback, BitVec.zero_add, BitVec.add_zero, slot, fieldOffset, peer, Bool.false_eq_true, if_false]
    · change some (0#64 + slot) = some slot
      rw [BitVec.zero_add]
    · change some (0#64 + needle initial) = some (needle initial)
      rw [BitVec.zero_add]
  · have ptr : Gpr.read (prepared base 37 s) .x20 = some slot :=
      (read_put_other _ _ _ _ (by decide)).trans ready.slot
    obtain ⟨a, c⟩ := ready.cursor.addAt (j := 38) entry .x10 .x20 slot 32 ptr rfl rfl
    have epPtr : Gpr.read (prepared base 38 (writeAdvance base 37 s .x10 (slot + 32#64) (sitePC base 38)))
        .x18 = some (endpoint initial) := by
      simpa (config := {decide := true}) only [Gpr.read, prepared, writeAdvance, Gpr.write, read_put_other] using ready.endpoint
    obtain ⟨b, d⟩ := c.sumAt (j := 39) entry .x11 .zero .x18 0 (endpoint initial) rfl epPtr rfl rfl
    obtain ⟨h, f⟩ := d.addAt (j := 40) entry .x12 .zero 0 32 rfl rfl rfl
    refine ⟨_, a.append (b.append h), ⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, rfl⟩
    all_goals
      simp (config := {decide := true}) only [prepared, writeAdvance, Gpr.write, read_put_other, read_put,
        ready.needle, ready.endpoint, ready.slot, ready.count, ready.clock, ready.fallback, BitVec.zero_add, slot, fieldOffset, peer, Bool.true_eq, if_true]
    · rfl
    · change some (0#64 + endpoint initial) = some (endpoint initial)
      rw [BitVec.zero_add]

theorem probe_field {p : Placement} {initial s : Machine} {base : Address} {index count : Nat}
    (callee : CheckedCompare) (entry : Entry p initial base) (ep : Bool) (listed : index < slotCount)
    (ready : LoopState p initial base (if ep then 37 else 32) s index count) :
    ∃ t, Replay base (link initial) s (probeFieldTrace p initial base index ep) t ∧
      LoopState p initial base (if fieldMatches p initial index ep then (if ep then 42 else 37) else 44)
        t index count ∧ t.regs.get? .x22 = s.regs.get? .x22 ∧ t.mem = s.mem := by
  obtain ⟨u, setup, args, left, right, size, keptR22, keptMem⟩ := compare_input entry ep ready
  obtain ⟨v, called, ret, result, needle, endpoint, fallback, slot, count, reserve, clock, mem⟩ :=
    invoke_compare callee entry ep args.cursor index listed left right size
  have keeps : LoopState p initial base (afterCompare ep) v index _ :=
    ⟨ret, needle.trans args.needle, endpoint.trans args.endpoint, slot.trans args.slot, count.trans args.count, clock.trans args.clock, fallback.trans args.fallback⟩
  have cmp : Gpr.read (prepared base (afterCompare ep) v) .x10 = some (fieldResult p initial index ep) :=
    (read_put_other _ _ _ _ (by decide)).trans result
  have test := zero_test p initial index ep
  have keptSpare : v.regs.get? .x22 = s.regs.get? .x22 := reserve.trans keptR22
  have keptMemory : v.mem = s.mem := mem.trans keptMem
  have before := setup.raw.append called
  cases ep
  · cases hit : fieldMatches p initial index false
    · obtain ⟨step, next⟩ := ret.branchAt (j := 44) entry .x10 _ true true 22 cmp rfl (test.trans (congrArg Bool.not hit)) rfl
      exact ⟨jumpTo v (sitePC base 44), by simpa only [probeFieldTrace, Bool.false_eq_true, if_false] using before.append step.raw,
        by simpa only [hit, Bool.false_eq_true, if_false] using unchanged_branch keeps next, (by simpa (config := {decide := true}) only [jumpTo, read_put_other] using keptSpare), keptMemory⟩
    · obtain ⟨step, next⟩ := ret.branchAt (j := 37) entry .x10 _ true false 22 cmp rfl (test.trans (congrArg Bool.not hit)) rfl
      exact ⟨jumpTo v (sitePC base 37), by simpa only [probeFieldTrace, Bool.false_eq_true, if_false] using before.append step.raw,
        by simpa only [hit, Bool.true_eq, Bool.false_eq_true, if_true, if_false] using unchanged_branch keeps next, (by simpa (config := {decide := true}) only [jumpTo, read_put_other] using keptSpare), keptMemory⟩
  · cases hit : fieldMatches p initial index true
    · obtain ⟨step, next⟩ := ret.branchAt (j := 44) entry .x10 _ true true 6 cmp rfl (test.trans (congrArg Bool.not hit)) rfl
      exact ⟨jumpTo v (sitePC base 44), by simpa only [probeFieldTrace, Bool.true_eq, if_true] using before.append step.raw,
        by simpa only [hit, Bool.false_eq_true, if_false] using unchanged_branch keeps next, (by simpa (config := {decide := true}) only [jumpTo, read_put_other] using keptSpare), keptMemory⟩
    · obtain ⟨step, next⟩ := ret.branchAt (j := 42) entry .x10 _ true false 6 cmp rfl (test.trans (congrArg Bool.not hit)) rfl
      exact ⟨jumpTo v (sitePC base 42), by simpa only [probeFieldTrace, Bool.true_eq, if_true] using before.append step.raw,
        by simpa only [hit, Bool.true_eq, if_true] using unchanged_branch keeps next, (by simpa (config := {decide := true}) only [jumpTo, read_put_other] using keptSpare), keptMemory⟩

end Discv5.ChallengeFind.RISCV64
