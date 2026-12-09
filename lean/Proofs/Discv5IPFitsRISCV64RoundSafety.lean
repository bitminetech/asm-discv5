import Proofs.Discv5IPFitsRISCV64RoundTrace

namespace Discv5.IPFits.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

theorem excluded_round_trace_safety {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (i : Nat) (within : i < slots) :
    ∀ event ∈ [callerEvent base 54 (slotBase p s i + 104#64), callerEvent base 55, callerEvent base 56,
      callerEvent base 77, callerEvent base 78, callerEvent base 79], InputReadGranted p s event := by
  intro event belongs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at belongs
  rcases belongs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (fixed_slot_events entry i within).1
  all_goals constructor
  all_goals first | (intro a w impossible; cases impossible) | rfl

theorem active_family_mismatch_trace_safety {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (i : Nat) (within : i < slots) :
    ∀ event ∈ [callerEvent base 54 (slotBase p s i + 104#64), callerEvent base 55, callerEvent base 56,
      callerEvent base 57 (slotBase p s i + 80#64), callerEvent base 58 (candidateBase s + 8#64),
      callerEvent base 59, callerEvent base 77, callerEvent base 78, callerEvent base 79], InputReadGranted p s event := by
  intro event belongs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at belongs
  rcases belongs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact (fixed_slot_events entry i within).1 | exact (fixed_slot_events entry i within).2.1 | exact (fixed_candidate_events entry).2 | (constructor <;> first | (intro a w impossible; cases impossible) | rfl)

/-- The prefix call prepared from a scan slot retains the checked callee's
actual byte-read grants, including its complete fetched execution. -/
theorem prefix_from_slot_read_grants {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 60 s)
    (i : Nat) (within : i < slots) (plen : Address) (bits : plen.toNat ≤ 128)
    (slot : s.regs.get? .x20 = some (slotBase p initial i))
    (candidate : s.regs.get? .x9 = some (candidateBase initial))
    (prefixLength : s.regs.get? .x24 = some plen) :
    ∃ (final : Machine) (childTrace : List Discv5.Model.PrefixEqual.RISCV64.Observation), Replay base (returnPC initial) s
      ([Event.caller (callerEvent base 60), Event.caller (callerEvent base 61),
        Event.caller (callerEvent base 62), Event.caller (callerEvent base 63)] ++ childTrace.map Event.prefix) final ∧
      Cursor p initial base 64 final ∧
      final.regs.get? .x10 = some (Discv5.Reference.prefixEqual
        (Discv5.IPFits.RISCV64.slot p initial i).endpoint.byte
        (Discv5.IPFits.RISCV64.candidate p initial).byte plen.toNat) ∧
      childTrace.length ≤ 156 ∧ (∀ event ∈ childTrace, ∀ a, event.data = some a →
        InputData p initial a ∧ p.readable a) ∧
      (∀ r, Discv5.Model.PrefixEqual.RISCV64.writable r = false → r ≠ .x1 →
        final.regs.get? r = s.regs.get? r) := by
  obtain ⟨called, prep, atCall, left, right, count, preserved⟩ :=
    prefix_arguments_exact entry cursor _ _ _ slot candidate prefixLength
  obtain ⟨final, childTrace, run, resume, result, safety, kept⟩ :=
    prefix_child_run_bounded entry atCall i within plen bits left right count
  have reference := prefix_child_result entry atCall i within plen bits left right count
  rw [reference] at result
  refine ⟨final, childTrace, ?_, resume, result, safety.1, safety.2, ?_⟩
  · simpa using prep.toReplay.append run
  · intro r hw h1
    have hp : r ≠ .PC := by intro eq; subst r; contradiction
    have hn : r ≠ .nextPC := by intro eq; subst r; contradiction
    have h10 : r ≠ .x10 := by intro eq; subst r; contradiction
    have h11 : r ≠ .x11 := by intro eq; subst r; contradiction
    have h12 : r ≠ .x12 := by intro eq; subst r; contradiction
    exact (kept r hw h1).trans (preserved r hp hn h10 h11 h12)

theorem prefix_mismatch_round_read_grants {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 60 s)
    (i : Nat) (within : i < slots) (plen count : Address) (bits : plen.toNat ≤ 128)
    (slotReg : s.regs.get? .x20 = some (slotBase p initial i))
    (candidateReg : s.regs.get? .x9 = some (candidateBase initial))
    (prefixReg : s.regs.get? .x24 = some plen) (countReg : s.regs.get? .x21 = some count)
    (different : Discv5.Reference.prefixEqual (slot p initial i).endpoint.byte (candidate p initial).byte plen.toNat = 0#64) :
    ∃ (final : Machine) (childTrace : List Discv5.Model.PrefixEqual.RISCV64.Observation), Replay base (returnPC initial) s
      ([Event.caller (callerEvent base 60), Event.caller (callerEvent base 61),
        Event.caller (callerEvent base 62), Event.caller (callerEvent base 63)] ++ childTrace.map Event.prefix ++
        [Event.caller (callerEvent base 64), Event.caller (callerEvent base 77),
        Event.caller (callerEvent base 78), Event.caller (callerEvent base 79)]) final ∧
      Cursor p initial base (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) final ∧
      final.regs.get? .x20 = some (slotBase p initial i + 448#64) ∧
      final.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      final.regs.get? .x22 = s.regs.get? .x22 ∧ final.regs.get? .x23 = s.regs.get? .x23 ∧
      childTrace.length ≤ 156 ∧
      (∀ event ∈ childTrace, ∀ a, event.data = some a → InputData p initial a ∧ p.readable a) ∧
      ∀ r, Discv5.Model.PrefixEqual.RISCV64.writable r = false → r ≠ .x1 →
        r ≠ .x20 → r ≠ .x21 → final.regs.get? r = s.regs.get? r := by
  obtain ⟨u, trace, called, atReturn, result, bound, safety, kept⟩ :=
    prefix_from_slot_read_grants entry cursor i within plen bits slotReg candidateReg prefixReg
  rw [different] at result
  have gate := prefix_result_gate entry atReturn 0#64 result
  let v := advance u (sitePC base 77)
  have hp : v.regs.get? .x20 = some (slotBase p initial i) := by
    unfold v advance
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact (kept .x20 rfl (by decide)).trans slotReg
  have hc : v.regs.get? .x21 = some count := by
    unfold v advance
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact (kept .x21 rfl (by decide)).trans countReg
  obtain ⟨w, run, atEnd, hp', hc', preserved⟩ := scan_advance_exact entry gate.2 _ _ hp hc
  let z := advance w (sitePC base (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54))
  have last := scan_repeat_gate entry atEnd _ hc'
  refine ⟨z, trace, ?_, last.2, ?_, ?_, ?_, ?_, bound, safety, ?_⟩
  · simpa [List.append_assoc] using called.append (gate.1.toReplay.append (run.toReplay.append last.1.toReplay))
  · unfold z advance
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact hp'
  · unfold z advance
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact hc'
  · unfold z advance
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [preserved .x22 (by decide) (by decide) (by decide) (by decide)]
    unfold advance
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact kept .x22 rfl (by decide)
  · unfold z advance
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [preserved .x23 (by decide) (by decide) (by decide) (by decide)]
    unfold advance
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact kept .x23 rfl (by decide)
  · intro r hw h1 h20 h21
    have hpc : r ≠ .PC := by intro eq; subst r; contradiction
    have hn : r ≠ .nextPC := by intro eq; subst r; contradiction
    unfold z advance
    repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn]
    rw [preserved r hpc hn h20 h21]
    unfold advance
    repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn]
    exact kept r hw h1



theorem active_prefix_mismatch_round_read_grants {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 54 s)
    (i : Nat) (within : i < slots) (plen count excluded : Address) (bits : plen.toNat ≤ 128)
    (slotReg : s.regs.get? .x20 = some (slotBase p initial i))
    (excludedReg : s.regs.get? .x19 = some excluded)
    (candidateReg : s.regs.get? .x9 = some (candidateBase initial))
    (prefixReg : s.regs.get? .x24 = some plen) (countReg : s.regs.get? .x21 = some count)
    (active : (view p initial).byteAt (slotBase p initial i + 104#64) ≠ 0#8)
    (different : slotBase p initial i ≠ excluded)
    (familySame : mappedBytes (view p initial) (slotBase p initial i + 80#64) 8 =
      mappedBytes (view p initial) (candidateBase initial + 8#64) 8)
    (differentPrefix : Discv5.Reference.prefixEqual (slot p initial i).endpoint.byte (candidate p initial).byte plen.toNat = 0#64) :
    ∃ (final : Machine) (childTrace : List Discv5.Model.PrefixEqual.RISCV64.Observation), Replay base (returnPC initial) s
      ([Event.caller (callerEvent base 54 (slotBase p initial i + 104#64)), Event.caller (callerEvent base 55), Event.caller (callerEvent base 56),
        Event.caller (callerEvent base 57 (slotBase p initial i + 80#64)), Event.caller (callerEvent base 58 (candidateBase initial + 8#64)),
        Event.caller (callerEvent base 59), Event.caller (callerEvent base 60), Event.caller (callerEvent base 61),
        Event.caller (callerEvent base 62), Event.caller (callerEvent base 63)] ++ childTrace.map Event.prefix ++
        [Event.caller (callerEvent base 64), Event.caller (callerEvent base 77),
        Event.caller (callerEvent base 78), Event.caller (callerEvent base 79)]) final ∧
      Cursor p initial base (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) final ∧
      final.regs.get? .x20 = some (slotBase p initial i + 448#64) ∧
      final.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      childTrace.length ≤ 156 ∧
      (∀ event ∈ childTrace, ∀ a, event.data = some a → InputData p initial a ∧ p.readable a) ∧
      ∀ r, Discv5.Model.PrefixEqual.RISCV64.writable r = false → r ≠ .x1 →
        r ≠ .x5 → r ≠ .x6 → r ≠ .x20 → r ≠ .x21 → final.regs.get? r = s.regs.get? r := by
  obtain ⟨u, run, atPrefix, kept⟩ := active_family_match_to_prefix_exact entry cursor i within excluded slotReg excludedReg candidateReg active different familySame
  have hp := (kept .x20 (by decide) (by decide) (by decide) (by decide)).trans slotReg
  have hcand := (kept .x9 (by decide) (by decide) (by decide) (by decide)).trans candidateReg
  have hplen := (kept .x24 (by decide) (by decide) (by decide) (by decide)).trans prefixReg
  have hc := (kept .x21 (by decide) (by decide) (by decide) (by decide)).trans countReg
  obtain ⟨t, tail, run', atNext, hp', hc', _, _, bound, safety, kept'⟩ :=
    prefix_mismatch_round_read_grants entry atPrefix i within plen count bits hp hcand hplen hc differentPrefix
  refine ⟨t, tail, ?_, atNext, hp', hc', bound, safety, ?_⟩
  · simpa [List.append_assoc] using run.toReplay.append run'
  · intro r hw h1 h5 h6 h20 h21
    have hpc : r ≠ .PC := by intro eq; subst r; cases hw
    have hn : r ≠ .nextPC := by intro eq; subst r; cases hw
    exact (kept' r hw h1 h20 h21).trans (kept r hpc hn h5 h6)


def EventInputReadGranted (p : Placement) (s : Machine) : Event → Prop
  | .caller access => InputReadGranted p s access
  | .lan obs => ∀ a w, obs.read = some (a, w) → ∀ i < w,
      InputData p s (a + BitVec.ofNat 64 i) ∧ p.readable (a + BitVec.ofNat 64 i)
  | .prefix obs => ∀ a, obs.data = some a → InputData p s a ∧ p.readable a

theorem prefix_mismatch_events_read_granted {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (i : Nat) (within : i < slots)
    (childTrace : List Discv5.Model.PrefixEqual.RISCV64.Observation)
    (childSafe : ∀ event ∈ childTrace, ∀ a, event.data = some a → InputData p s a ∧ p.readable a) :
    ∀ event ∈ ([Event.caller (callerEvent base 54 (slotBase p s i + 104#64)), Event.caller (callerEvent base 55), Event.caller (callerEvent base 56),
        Event.caller (callerEvent base 57 (slotBase p s i + 80#64)), Event.caller (callerEvent base 58 (candidateBase s + 8#64)),
        Event.caller (callerEvent base 59), Event.caller (callerEvent base 60), Event.caller (callerEvent base 61),
        Event.caller (callerEvent base 62), Event.caller (callerEvent base 63)] ++ childTrace.map Event.prefix ++
        [Event.caller (callerEvent base 64), Event.caller (callerEvent base 77),
        Event.caller (callerEvent base 78), Event.caller (callerEvent base 79)]), EventInputReadGranted p s event := by
  intro event belongs
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at belongs
  rcases belongs with left | rfl | rfl | rfl | rfl
  · rcases left with pre | ⟨obs, present, rfl⟩
    · rcases pre with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp only [EventInputReadGranted]
      all_goals first | exact (fixed_slot_events entry i within).1 | exact (fixed_slot_events entry i within).2.1 | exact (fixed_candidate_events entry).2 | (constructor <;> first | (intro a w impossible; cases impossible) | rfl)
    · exact childSafe obs present
  all_goals simp only [EventInputReadGranted]
  all_goals constructor
  all_goals first | (intro a w impossible; cases impossible) | rfl

theorem count_matching_slot_read_grants {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 73 s)
    (i : Nat) (within : i < slots) (total bucketCount bucket count : Address)
    (pointer : s.regs.get? .x20 = some (slotBase p initial i))
    (totalReg : s.regs.get? .x22 = some total) (bucketReg : s.regs.get? .x23 = some bucketCount)
    (wanted : s.regs.get? .x18 = some bucket) (countReg : s.regs.get? .x21 = some count) :
    let scope := ((view p initial).byteAt (slotBase p initial i + 105#64)).zeroExtend 64
    ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧ Cursor p initial base 77 t ∧
      t.regs.get? .x20 = some (slotBase p initial i) ∧ t.regs.get? .x21 = some count ∧
      t.regs.get? .x22 = some (total + 1#64) ∧
      t.regs.get? .x23 = some (bucketCount + if scope = bucket then 1#64 else 0#64) ∧
      (∀ event ∈ trace, InputReadGranted p initial event) ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → r ≠ .x22 → r ≠ .x23 → t.regs.get? r = s.regs.get? r := by
  let scope := ((view p initial).byteAt (slotBase p initial i + 105#64)).zeroExtend 64
  let u := advanceData s (sitePC base 74) .x22 (total + 1#64)
  have first := increment_total entry cursor total totalReg
  have hp : u.regs.get? .x20 = some (slotBase p initial i) :=
    written_read _ _ (by decide) (by decide) (by decide) pointer
  let v := advanceData u (sitePC base 75) .x5 scope
  have second := read_slot_scope entry first.2 i within hp
  have hs : v.regs.get? .x5 = some scope := written_value _ _ (by decide)
  have hb : v.regs.get? .x18 = some bucket := by
    unfold v u advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact wanted
  have gate := scope_gate entry second.2 scope bucket hs hb
  by_cases same : scope = bucket
  · dsimp only at gate
    rw [if_pos same] at gate
    let w := advance v (sitePC base 76)
    have countBefore : w.regs.get? .x23 = some bucketCount := by
      unfold w v u advance advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      exact bucketReg
    let z := advanceData w (sitePC base 77) .x23 (bucketCount + 1#64)
    have inc := increment_bucket entry gate.2 bucketCount countBefore
    refine ⟨z, _, first.1.append (second.1.append (gate.1.append inc.1)), inc.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold z w v u advance advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      exact pointer
    · unfold z w v u advance advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      exact countReg
    · unfold z w v u advance advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      exact read_put _ _ _
    · change z.regs.get? .x23 = some (bucketCount + if scope = bucket then 1#64 else 0#64)
      rw [if_pos same]
      exact written_value _ _ (by decide)
    · intro event belongs
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at belongs
      rcases belongs with rfl | rfl | rfl | rfl
      all_goals first | exact (fixed_slot_events entry i within).2.2 | (constructor <;> first | (intro a w impossible; cases impossible) | rfl)
    · intro r hpc hn h5 h22 h23
      unfold z w v u advance advanceData
      repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h5] | rw [read_put_other _ _ _ _ h22] | rw [read_put_other _ _ _ _ h23]
  · dsimp only at gate
    rw [if_neg same] at gate
    let w := advance v (sitePC base 77)
    refine ⟨w, _, first.1.append (second.1.append gate.1), gate.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold w v u advance advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      exact pointer
    · unfold w v u advance advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      exact countReg
    · unfold w v u advance advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      exact read_put _ _ _
    · change w.regs.get? .x23 = some (bucketCount + if scope = bucket then 1#64 else 0#64)
      rw [if_neg same, BitVec.add_zero]
      unfold w v u advance advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      exact bucketReg
    · intro event belongs
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at belongs
      rcases belongs with rfl | rfl | rfl
      all_goals first | exact (fixed_slot_events entry i within).2.2 | (constructor <;> first | (intro a w impossible; cases impossible) | rfl)
    · intro r hpc hn h5 h22 h23
      unfold w v u advance advanceData
      repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h5] | rw [read_put_other _ _ _ _ h22]



theorem counted_slot_round_read_grants {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 73 s)
    (i : Nat) (within : i < slots) (total bucketCount bucket count : Address)
    (pointer : s.regs.get? .x20 = some (slotBase p initial i))
    (totalReg : s.regs.get? .x22 = some total) (bucketReg : s.regs.get? .x23 = some bucketCount)
    (wanted : s.regs.get? .x18 = some bucket) (countReg : s.regs.get? .x21 = some count) :
    let scope := ((view p initial).byteAt (slotBase p initial i + 105#64)).zeroExtend 64
    let next : Index := if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54
    ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧ Cursor p initial base next t ∧
      t.regs.get? .x20 = some (slotBase p initial i + 448#64) ∧
      t.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      t.regs.get? .x22 = some (total + 1#64) ∧
      t.regs.get? .x23 = some (bucketCount + if scope = bucket then 1#64 else 0#64) ∧
      (∀ event ∈ trace, InputReadGranted p initial event) ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → t.regs.get? r = s.regs.get? r := by
  obtain ⟨u, tr, run, atEnd, hp, hc, ht, hb, bound, kept⟩ :=
    count_matching_slot_read_grants entry cursor i within total bucketCount bucket count pointer totalReg bucketReg wanted countReg
  obtain ⟨t, run', atNext, hp', hc', kept'⟩ := finish_scan_iteration_exact entry atEnd _ count hp hc
  refine ⟨t, _, run.append run', atNext, hp', hc', ?_, ?_, ?_, ?_⟩
  · exact (kept' .x22 (by decide) (by decide) (by decide) (by decide)).trans ht
  · exact (kept' .x23 (by decide) (by decide) (by decide) (by decide)).trans hb
  · intro event belongs
    simp only [List.mem_append] at belongs
    rcases belongs with inCount | inFinish
    · exact bound event inCount
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at inFinish
      rcases inFinish with rfl | rfl | rfl
      all_goals constructor
      all_goals first | (intro a w impossible; cases impossible) | rfl
  · intro r hpc hn h5 h20 h21 h22 h23
    exact (kept' r hpc hn h20 h21).trans (kept r hpc hn h5 h22 h23)



theorem enabled_counted_slot_round_read_grants {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 65 s)
    (i : Nat) (within : i < slots) (total bucketCount bucket count : Address)
    (state : s.regs.get? .x25 = some (stateBase p initial))
    (enabled : mappedBytes (view p initial) ((stateBase p initial + 0x828#64) + (0 : BitVec 12).signExtend 64) 8 ≠ 0#64)
    (pointer : s.regs.get? .x20 = some (slotBase p initial i))
    (totalReg : s.regs.get? .x22 = some total) (bucketReg : s.regs.get? .x23 = some bucketCount)
    (wanted : s.regs.get? .x18 = some bucket) (countReg : s.regs.get? .x21 = some count) :
    let scope := ((view p initial).byteAt (slotBase p initial i + 105#64)).zeroExtend 64
    let next : Index := if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54
    ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧ Cursor p initial base next t ∧
      t.regs.get? .x20 = some (slotBase p initial i + 448#64) ∧
      t.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      t.regs.get? .x22 = some (total + 1#64) ∧
      t.regs.get? .x23 = some (bucketCount + if scope = bucket then 1#64 else 0#64) ∧
      (∀ event ∈ trace, InputReadGranted p initial event) ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → r ≠ .x17 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → t.regs.get? r = s.regs.get? r := by
  obtain ⟨u, run, atCount, kept⟩ := enabled_scan_lan_bypass_exact entry cursor state enabled
  have hp := (kept .x20 (by decide) (by decide) (by decide) (by decide)).trans pointer
  have ht := (kept .x22 (by decide) (by decide) (by decide) (by decide)).trans totalReg
  have hb := (kept .x23 (by decide) (by decide) (by decide) (by decide)).trans bucketReg
  have hw := (kept .x18 (by decide) (by decide) (by decide) (by decide)).trans wanted
  have hc := (kept .x21 (by decide) (by decide) (by decide) (by decide)).trans countReg
  obtain ⟨t, tr', run', atNext, hp', hc', ht', hb', bound, kept'⟩ :=
    counted_slot_round_read_grants entry atCount i within total bucketCount bucket count hp ht hb hw hc
  refine ⟨t, _, run.append run', atNext, hp', hc', ht', hb', ?_, ?_⟩
  · intro event belongs
    simp only [List.mem_append] at belongs
    rcases belongs with inBypass | inCount
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at inBypass
      rcases inBypass with rfl | rfl | rfl | rfl | rfl
      all_goals first | (simpa [policyLoan, BitVec.add_assoc] using (fixed_policy_events entry).2.2.2.2.2.1) | (constructor <;> first | (intro a w impossible; cases impossible) | rfl)
    · exact bound event inCount
  · intro r hpc hn h5 h17 h20 h21 h22 h23
    exact (kept' r hpc hn h5 h20 h21 h22 h23).trans (kept r hpc hn h17 h5)



theorem prefix_match_enabled_round_read_grants {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 64 s)
    (i : Nat) (within : i < slots) (total bucketCount bucket count prefixVal : Address)
    (prefixReg : s.regs.get? .x10 = some prefixVal) (nonzeroPrefix : prefixVal ≠ 0#64)
    (state : s.regs.get? .x25 = some (stateBase p initial))
    (enabled : mappedBytes (view p initial) ((stateBase p initial + 0x828#64) + (0 : BitVec 12).signExtend 64) 8 ≠ 0#64)
    (pointer : s.regs.get? .x20 = some (slotBase p initial i))
    (totalReg : s.regs.get? .x22 = some total) (bucketReg : s.regs.get? .x23 = some bucketCount)
    (wanted : s.regs.get? .x18 = some bucket) (countReg : s.regs.get? .x21 = some count) :
    let scope := ((view p initial).byteAt (slotBase p initial i + 105#64)).zeroExtend 64
    let next : Index := if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54
    ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧ Cursor p initial base next t ∧
      t.regs.get? .x20 = some (slotBase p initial i + 448#64) ∧
      t.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      t.regs.get? .x22 = some (total + 1#64) ∧
      t.regs.get? .x23 = some (bucketCount + if scope = bucket then 1#64 else 0#64) ∧
      (∀ event ∈ trace, InputReadGranted p initial event) ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → r ≠ .x17 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → t.regs.get? r = s.regs.get? r := by
  let u := advance s (sitePC base 65)
  have branch := prefix_result_gate entry cursor prefixVal prefixReg
  rw [if_neg nonzeroPrefix] at branch
  have keep (r : Register) (hpc : r ≠ .PC) (hn : r ≠ .nextPC) : u.regs.get? r = s.regs.get? r := by
    unfold u advance
    rw [read_put_other _ _ _ _ hpc, read_put_other _ _ _ _ hn]
  have hs := (keep .x25 (by decide) (by decide)).trans state
  have hp := (keep .x20 (by decide) (by decide)).trans pointer
  have ht := (keep .x22 (by decide) (by decide)).trans totalReg
  have hb := (keep .x23 (by decide) (by decide)).trans bucketReg
  have hw := (keep .x18 (by decide) (by decide)).trans wanted
  have hc := (keep .x21 (by decide) (by decide)).trans countReg
  obtain ⟨t, tr, run, atNext, hp', hc', ht', hb', bound, kept⟩ :=
    enabled_counted_slot_round_read_grants entry branch.2 i within total bucketCount bucket count hs enabled hp ht hb hw hc
  refine ⟨t, _, branch.1.append run, atNext, hp', hc', ht', hb', ?_, ?_⟩
  · intro event belongs
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at belongs
    rcases belongs with rfl | inTail
    · constructor
      · intro a w impossible; cases impossible
      · rfl
    · exact bound event inTail
  · intro r hpc hn h5 h17 h20 h21 h22 h23
    exact (kept r hpc hn h5 h17 h20 h21 h22 h23).trans (keep r hpc hn)



theorem prefix_setup_events_read_granted {p : Placement} {s : Machine} {base : Address}
    (childTrace : List Discv5.Model.PrefixEqual.RISCV64.Observation)
    (childSafe : ∀ event ∈ childTrace, ∀ a, event.data = some a → InputData p s a ∧ p.readable a) :
    ∀ event ∈ ([Event.caller (callerEvent base 60), Event.caller (callerEvent base 61),
      Event.caller (callerEvent base 62), Event.caller (callerEvent base 63)] ++ childTrace.map Event.prefix),
      EventInputReadGranted p s event := by
  intro event belongs
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at belongs
  rcases belongs with pre | ⟨obs, present, rfl⟩
  · rcases pre with rfl | rfl | rfl | rfl
    all_goals simp only [EventInputReadGranted]
    all_goals constructor
    all_goals first | (intro a w impossible; cases impossible) | rfl
  · exact childSafe obs present

theorem prefix_match_enabled_from_slot_read_grants {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 60 s)
    (i : Nat) (within : i < slots) (plen total bucketCount bucket count : Address) (bits : plen.toNat ≤ 128)
    (slotReg : s.regs.get? .x20 = some (slotBase p initial i))
    (candidateReg : s.regs.get? .x9 = some (candidateBase initial))
    (prefixReg : s.regs.get? .x24 = some plen) (countReg : s.regs.get? .x21 = some count)
    (state : s.regs.get? .x25 = some (stateBase p initial))
    (totalReg : s.regs.get? .x22 = some total) (bucketReg : s.regs.get? .x23 = some bucketCount)
    (wanted : s.regs.get? .x18 = some bucket)
    (same : Discv5.Reference.prefixEqual (slot p initial i).endpoint.byte (candidate p initial).byte plen.toNat ≠ 0#64)
    (enabled : mappedBytes (view p initial) ((stateBase p initial + 0x828#64) + (0 : BitVec 12).signExtend 64) 8 ≠ 0#64) :
    let scope := ((view p initial).byteAt (slotBase p initial i + 105#64)).zeroExtend 64
    ∃ final trace, Replay base (returnPC initial) s trace final ∧
      Cursor p initial base (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) final ∧
      final.regs.get? .x20 = some (slotBase p initial i + 448#64) ∧
      final.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      final.regs.get? .x22 = some (total + 1#64) ∧
      final.regs.get? .x23 = some (bucketCount + if scope = bucket then 1#64 else 0#64) ∧
      (∀ event ∈ trace, EventInputReadGranted p initial event) ∧
      ∀ r, Discv5.Model.PrefixEqual.RISCV64.writable r = false → r ≠ .x1 →
        r ≠ .x5 → r ≠ .x17 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 →
        final.regs.get? r = s.regs.get? r := by
  obtain ⟨u, tr, called, atReturn, result, bound, safety, kept⟩ :=
    prefix_from_slot_read_grants entry cursor i within plen bits slotReg candidateReg prefixReg
  have hs := (kept .x25 rfl (by decide)).trans state
  have hp := (kept .x20 rfl (by decide)).trans slotReg
  have ht := (kept .x22 rfl (by decide)).trans totalReg
  have hb := (kept .x23 rfl (by decide)).trans bucketReg
  have hw := (kept .x18 rfl (by decide)).trans wanted
  have hc := (kept .x21 rfl (by decide)).trans countReg
  obtain ⟨t, tail, run, atNext, hp', hc', ht', hb', tailBound, preserved⟩ :=
    prefix_match_enabled_round_read_grants entry atReturn i within total bucketCount bucket count _ result same hs enabled hp ht hb hw hc
  refine ⟨t, _, called.append run.toReplay, atNext, hp', hc', ht', hb', ?_, ?_⟩
  · intro event belongs
    simp only [List.mem_append] at belongs
    rcases belongs with fromChild | fromTail
    · apply prefix_setup_events_read_granted tr safety event
      simpa only [List.mem_append] using fromChild
    · simp only [List.mem_map] at fromTail
      obtain ⟨obs, present, rfl⟩ := fromTail
      exact tailBound obs present
  · intro r hw h1 h5 h17 h20 h21 h22 h23
    have hpc : r ≠ .PC := by intro eq; subst r; contradiction
    have hn : r ≠ .nextPC := by intro eq; subst r; contradiction
    exact (preserved r hpc hn h5 h17 h20 h21 h22 h23).trans (kept r hw h1)



theorem active_prefix_match_enabled_round_read_grants {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 54 s)
    (i : Nat) (within : i < slots) (plen total bucketCount bucket count excluded : Address) (bits : plen.toNat ≤ 128)
    (slotReg : s.regs.get? .x20 = some (slotBase p initial i))
    (excludedReg : s.regs.get? .x19 = some excluded)
    (candidateReg : s.regs.get? .x9 = some (candidateBase initial))
    (prefixReg : s.regs.get? .x24 = some plen) (countReg : s.regs.get? .x21 = some count)
    (state : s.regs.get? .x25 = some (stateBase p initial))
    (totalReg : s.regs.get? .x22 = some total) (bucketReg : s.regs.get? .x23 = some bucketCount)
    (wanted : s.regs.get? .x18 = some bucket)
    (active : (view p initial).byteAt (slotBase p initial i + 104#64) ≠ 0#8)
    (different : slotBase p initial i ≠ excluded)
    (familySame : mappedBytes (view p initial) (slotBase p initial i + 80#64) 8 =
      mappedBytes (view p initial) (candidateBase initial + 8#64) 8)
    (same : Discv5.Reference.prefixEqual (slot p initial i).endpoint.byte (candidate p initial).byte plen.toNat ≠ 0#64)
    (enabled : mappedBytes (view p initial) ((stateBase p initial + 0x828#64) + (0 : BitVec 12).signExtend 64) 8 ≠ 0#64) :
    let scope := ((view p initial).byteAt (slotBase p initial i + 105#64)).zeroExtend 64
    ∃ final trace, Replay base (returnPC initial) s trace final ∧
      Cursor p initial base (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) final ∧
      final.regs.get? .x20 = some (slotBase p initial i + 448#64) ∧
      final.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      final.regs.get? .x22 = some (total + 1#64) ∧
      final.regs.get? .x23 = some (bucketCount + if scope = bucket then 1#64 else 0#64) ∧
      (∀ event ∈ trace, EventInputReadGranted p initial event) ∧
      ∀ r, Discv5.Model.PrefixEqual.RISCV64.writable r = false → r ≠ .x1 →
        r ≠ .x5 → r ≠ .x6 → r ≠ .x17 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 →
        final.regs.get? r = s.regs.get? r := by
  obtain ⟨u, run, atPrefix, kept⟩ := active_family_match_to_prefix_exact entry cursor i within excluded slotReg excludedReg candidateReg active different familySame
  have hp := (kept .x20 (by decide) (by decide) (by decide) (by decide)).trans slotReg
  have hcand := (kept .x9 (by decide) (by decide) (by decide) (by decide)).trans candidateReg
  have hplen := (kept .x24 (by decide) (by decide) (by decide) (by decide)).trans prefixReg
  have hc := (kept .x21 (by decide) (by decide) (by decide) (by decide)).trans countReg
  have hs := (kept .x25 (by decide) (by decide) (by decide) (by decide)).trans state
  have ht := (kept .x22 (by decide) (by decide) (by decide) (by decide)).trans totalReg
  have hb := (kept .x23 (by decide) (by decide) (by decide) (by decide)).trans bucketReg
  have hw := (kept .x18 (by decide) (by decide) (by decide) (by decide)).trans wanted
  obtain ⟨t, tail, run', atNext, hp', hc', ht', hb', bound, kept'⟩ :=
    prefix_match_enabled_from_slot_read_grants entry atPrefix i within plen total bucketCount bucket count bits hp hcand hplen hc hs ht hb hw same enabled
  refine ⟨t, _, run.toReplay.append run', atNext, hp', hc', ht', hb', ?_, ?_⟩
  · intro event belongs
    simp only [List.mem_append, List.mem_map] at belongs
    rcases belongs with ⟨obs, present, rfl⟩ | inTail
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at present
      rcases present with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp only [EventInputReadGranted]
      all_goals first | exact (fixed_slot_events entry i within).1 | exact (fixed_slot_events entry i within).2.1 | exact (fixed_candidate_events entry).2 | (constructor <;> first | (intro a w impossible; cases impossible) | rfl)
    · exact bound event inTail
  · intro r hwritable h1 h5 h6 h17 h20 h21 h22 h23
    have hpc : r ≠ .PC := by intro eq; subst r; cases hwritable
    have hn : r ≠ .nextPC := by intro eq; subst r; cases hwritable
    exact (kept' r hwritable h1 h5 h17 h20 h21 h22 h23).trans (kept r hpc hn h5 h6)



theorem slot_lan_run_read_grants {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 71 s)
    (i : Nat) (within : i < slots)
    (pointer : s.regs.get? .x10 = some (slotBase p initial i + 72#64))
    (familySame : mappedBytes (view p initial) (slotBase p initial i + 80#64) 8 =
      mappedBytes (view p initial) (candidateBase initial + 8#64) 8) :
    ∃ final trace, Replay base (returnPC initial) s trace final ∧ Cursor p initial base 72 final ∧
      final.regs.get? .x10 = some (Discv5.IPLAN.reference
        (Discv5.IPLAN.RISCV64.family (view p (enterSlotLAN s base)) (slotBase p initial i + 72#64))
        (Discv5.IPLAN.RISCV64.address (view p (enterSlotLAN s base)) (slotBase p initial i + 72#64))) ∧
      (∀ event ∈ trace, EventInputReadGranted p initial event) ∧
      ∀ r, Discv5.IPLAN.RISCV64.writable r = false → r ≠ .x1 → final.regs.get? r = s.regs.get? r := by
  let u := enterSlotLAN s base
  have call := invoke_slot_lan entry cursor
  obtain ⟨final, childTrace, run, kept, memory, returned, result⟩ := slot_lan_completed entry cursor i within pointer familySame
  have resume : ∃ site ∈ sites, final.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset) := by
    exact ⟨siteAt 72, site_mem 72, returned⟩
  have replay : Replay base (returnPC initial) u (childTrace.map Event.lan) final := by
    simpa using (Replay.lan call.2.2.1 (lan_target_inside entry) run resume (Replay.done final))
  have frame : Frame p initial final := call.2.1.lanFrame kept memory
  have sp : final.regs.get? .x2 = some (stack initial).base :=
    (kept.registers .x2 rfl).trans call.2.2.2.2.1
  have spills : SpillsIntact p initial final := by
    intro j hj k hk
    rw [memory]
    exact call.2.2.2.2.2 j hj k hk
  have safety := slot_lan_call_safety entry cursor i within pointer familySame run
  refine ⟨final, _, call.1.toReplay.append replay, ⟨returned, frame, sp, spills⟩, result, ?_, ?_⟩
  · intro event belongs
    simp only [List.map_cons, List.map_nil, List.nil_append, List.cons_append,
      List.mem_cons, List.mem_map] at belongs
    rcases belongs with rfl | ⟨obs, present, rfl⟩
    · constructor
      · intro a w impossible; cases impossible
      · rfl
    · intro a w actual
      exact (safety.2 obs present a w actual).2.2
  · intro r untouched notLink
    have notPC : r ≠ .PC := by intro eq; subst r; cases untouched
    have notNext : r ≠ .nextPC := by intro eq; subst r; cases untouched
    rw [kept.registers r untouched]
    unfold enterSlotLAN advanceData
    repeat first | rw [read_put_other _ _ _ _ notPC] | rw [read_put_other _ _ _ _ notNext] |
      rw [read_put_other _ _ _ _ notLink]





theorem slot_lan_zero_round_read_grants {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 71 s)
    (i : Nat) (within : i < slots) (total bucketCount bucket count : Address)
    (arg : s.regs.get? .x10 = some (slotBase p initial i + 72#64))
    (pointer : s.regs.get? .x20 = some (slotBase p initial i))
    (totalReg : s.regs.get? .x22 = some total) (bucketReg : s.regs.get? .x23 = some bucketCount)
    (wanted : s.regs.get? .x18 = some bucket) (countReg : s.regs.get? .x21 = some count)
    (familySame : mappedBytes (view p initial) (slotBase p initial i + 80#64) 8 =
      mappedBytes (view p initial) (candidateBase initial + 8#64) 8)
    (nonLAN : Discv5.IPLAN.reference (slot p initial i).endpoint.family (slot p initial i).endpoint.address = 0#64) :
    let scope := ((view p initial).byteAt (slotBase p initial i + 105#64)).zeroExtend 64
    ∃ final trace, Replay base (returnPC initial) s trace final ∧
      Cursor p initial base (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) final ∧
      final.regs.get? .x20 = some (slotBase p initial i + 448#64) ∧
      final.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      final.regs.get? .x22 = some (total + 1#64) ∧
      final.regs.get? .x23 = some (bucketCount + if scope = bucket then 1#64 else 0#64) ∧
      (∀ event ∈ trace, EventInputReadGranted p initial event) ∧
      ∀ r, Discv5.IPLAN.RISCV64.writable r = false → r ≠ .x1 →
        r ≠ .x5 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → final.regs.get? r = s.regs.get? r := by
  obtain ⟨u, tr, run, atResult, value, bound, kept⟩ := slot_lan_run_read_grants entry cursor i within arg familySame
  rw [slot_lan_reference entry cursor i within, nonLAN] at value
  have branch := scan_lan_result_gate entry atResult 0#64 value
  let v := advance u (sitePC base 73)
  have preserve (r : Register) (hpc : r ≠ .PC) (hn : r ≠ .nextPC)
      (hw : Discv5.IPLAN.RISCV64.writable r = false) (h1 : r ≠ .x1) : v.regs.get? r = s.regs.get? r := by
    unfold v advance
    repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn]
    exact kept r hw h1
  have hp := (preserve .x20 (by decide) (by decide) rfl (by decide)).trans pointer
  have hc := (preserve .x21 (by decide) (by decide) rfl (by decide)).trans countReg
  have ht := (preserve .x22 (by decide) (by decide) rfl (by decide)).trans totalReg
  have hb := (preserve .x23 (by decide) (by decide) rfl (by decide)).trans bucketReg
  have hw := (preserve .x18 (by decide) (by decide) rfl (by decide)).trans wanted
  obtain ⟨t, tail, run', atNext, hp', hc', ht', hb', tailBound, kept'⟩ :=
    counted_slot_round_read_grants entry branch.2 i within total bucketCount bucket count hp ht hb hw hc
  refine ⟨t, _, run.append (branch.1.toReplay.append run'.toReplay), atNext, hp', hc', ht', hb', ?_, ?_⟩
  · intro event belongs
    simp only [List.mem_append, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at belongs
    rcases belongs with first | rfl | ⟨obs, present, rfl⟩
    · exact bound event first
    · constructor
      · intro a w impossible; cases impossible
      · rfl
    · exact tailBound obs present
  · intro r hwritable h1 h5 h20 h21 h22 h23
    have hpc : r ≠ .PC := by intro eq; subst r; cases hwritable
    have hn : r ≠ .nextPC := by intro eq; subst r; cases hwritable
    exact (kept' r hpc hn h5 h20 h21 h22 h23).trans (preserve r hpc hn hwritable h1)



theorem slot_lan_nonzero_round_read_grants {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 71 s)
    (i : Nat) (within : i < slots) (count : Address)
    (arg : s.regs.get? .x10 = some (slotBase p initial i + 72#64))
    (pointer : s.regs.get? .x20 = some (slotBase p initial i)) (countReg : s.regs.get? .x21 = some count)
    (familySame : mappedBytes (view p initial) (slotBase p initial i + 80#64) 8 =
      mappedBytes (view p initial) (candidateBase initial + 8#64) 8)
    (isLAN : Discv5.IPLAN.reference (slot p initial i).endpoint.family (slot p initial i).endpoint.address ≠ 0#64) :
    ∃ final trace, Replay base (returnPC initial) s trace final ∧
      Cursor p initial base (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) final ∧
      final.regs.get? .x20 = some (slotBase p initial i + 448#64) ∧
      final.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      (∀ event ∈ trace, EventInputReadGranted p initial event) ∧
      ∀ r, Discv5.IPLAN.RISCV64.writable r = false → r ≠ .x1 →
        r ≠ .x20 → r ≠ .x21 → final.regs.get? r = s.regs.get? r := by
  obtain ⟨u, tr, run, atResult, value, bound, kept⟩ := slot_lan_run_read_grants entry cursor i within arg familySame
  rw [slot_lan_reference entry cursor i within] at value
  let result := Discv5.IPLAN.reference (slot p initial i).endpoint.family (slot p initial i).endpoint.address
  have branch := scan_lan_result_gate entry atResult result value
  rw [if_neg isLAN] at branch
  let v := advance u (sitePC base 77)
  have preserve (r : Register) (hpc : r ≠ .PC) (hn : r ≠ .nextPC)
      (hw : Discv5.IPLAN.RISCV64.writable r = false) (h1 : r ≠ .x1) : v.regs.get? r = s.regs.get? r := by
    unfold v advance
    repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn]
    exact kept r hw h1
  have hp := (preserve .x20 (by decide) (by decide) rfl (by decide)).trans pointer
  have hc := (preserve .x21 (by decide) (by decide) rfl (by decide)).trans countReg
  obtain ⟨t, run', atNext, hp', hc', kept'⟩ := finish_scan_iteration_exact entry branch.2 _ count hp hc
  refine ⟨t, _, run.append (branch.1.toReplay.append run'.toReplay), atNext, hp', hc', ?_, ?_⟩
  · intro event belongs
    simp only [List.mem_append, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at belongs
    rcases belongs with first | rfl | rfl | rfl | rfl
    · exact bound event first
    all_goals simp only [EventInputReadGranted]
    all_goals constructor
    all_goals first | (intro a w impossible; cases impossible) | rfl
  · intro r hw h1 h20 h21
    have hpc : r ≠ .PC := by intro eq; subst r; cases hw
    have hn : r ≠ .nextPC := by intro eq; subst r; cases hw
    exact (kept' r hpc hn h20 h21).trans (preserve r hpc hn hw h1)



theorem disabled_scan_nonLAN_round_read_grants {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 65 s)
    (i : Nat) (within : i < slots) (total bucketCount bucket count : Address)
    (state : s.regs.get? .x25 = some (stateBase p initial))
    (pointer : s.regs.get? .x20 = some (slotBase p initial i))
    (totalReg : s.regs.get? .x22 = some total) (bucketReg : s.regs.get? .x23 = some bucketCount)
    (wanted : s.regs.get? .x18 = some bucket) (countReg : s.regs.get? .x21 = some count)
    (familySame : mappedBytes (view p initial) (slotBase p initial i + 80#64) 8 =
      mappedBytes (view p initial) (candidateBase initial + 8#64) 8)
    (disabled : mappedBytes (view p initial) ((stateBase p initial + 0x828#64) + (0 : BitVec 12).signExtend 64) 8 = 0#64)
    (nonLAN : Discv5.IPLAN.reference (slot p initial i).endpoint.family (slot p initial i).endpoint.address = 0#64) :
    let scope := ((view p initial).byteAt (slotBase p initial i + 105#64)).zeroExtend 64
    ∃ final trace, Replay base (returnPC initial) s trace final ∧
      Cursor p initial base (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) final ∧
      final.regs.get? .x20 = some (slotBase p initial i + 448#64) ∧
      final.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      final.regs.get? .x22 = some (total + 1#64) ∧
      final.regs.get? .x23 = some (bucketCount + if scope = bucket then 1#64 else 0#64) ∧
      (∀ event ∈ trace, EventInputReadGranted p initial event) ∧
      ∀ r, Discv5.IPLAN.RISCV64.writable r = false → r ≠ .x1 →
        r ≠ .x17 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → final.regs.get? r = s.regs.get? r := by
  obtain ⟨u, run, atCall, arg, kept⟩ := disabled_scan_lan_to_call_exact entry cursor i state pointer disabled
  have hp := (kept .x20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans pointer
  have hc := (kept .x21 (by decide) (by decide) (by decide) (by decide) (by decide)).trans countReg
  have ht := (kept .x22 (by decide) (by decide) (by decide) (by decide) (by decide)).trans totalReg
  have hb := (kept .x23 (by decide) (by decide) (by decide) (by decide) (by decide)).trans bucketReg
  have hw := (kept .x18 (by decide) (by decide) (by decide) (by decide) (by decide)).trans wanted
  obtain ⟨t, tail, run', atNext, hp', hc', ht', hb', bound, kept'⟩ :=
    slot_lan_zero_round_read_grants entry atCall i within total bucketCount bucket count arg hp ht hb hw hc familySame nonLAN
  refine ⟨t, _, run.toReplay.append run', atNext, hp', hc', ht', hb', ?_, ?_⟩
  · intro event belongs
    simp only [List.mem_append, List.mem_map] at belongs
    rcases belongs with ⟨obs, present, rfl⟩ | rest
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at present
      rcases present with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp only [EventInputReadGranted]
      all_goals first | (simpa [policyLoan, BitVec.add_assoc] using (fixed_policy_events entry).2.2.2.2.2.1) | (constructor <;> first | (intro a w impossible; cases impossible) | rfl)
    · exact bound event rest
  · intro r hwritable h1 h17 h20 h21 h22 h23
    have hpc : r ≠ .PC := by intro eq; subst r; cases hwritable
    have hn : r ≠ .nextPC := by intro eq; subst r; cases hwritable
    have h5 : r ≠ .x5 := by intro eq; subst r; cases hwritable
    have h10 : r ≠ .x10 := by intro eq; subst r; cases hwritable
    exact (kept' r hwritable h1 h5 h20 h21 h22 h23).trans (kept r hpc hn h17 h5 h10)

theorem disabled_scan_LAN_round_read_grants {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 65 s)
    (i : Nat) (within : i < slots) (count : Address)
    (state : s.regs.get? .x25 = some (stateBase p initial))
    (pointer : s.regs.get? .x20 = some (slotBase p initial i)) (countReg : s.regs.get? .x21 = some count)
    (familySame : mappedBytes (view p initial) (slotBase p initial i + 80#64) 8 =
      mappedBytes (view p initial) (candidateBase initial + 8#64) 8)
    (disabled : mappedBytes (view p initial) ((stateBase p initial + 0x828#64) + (0 : BitVec 12).signExtend 64) 8 = 0#64)
    (isLAN : Discv5.IPLAN.reference (slot p initial i).endpoint.family (slot p initial i).endpoint.address ≠ 0#64) :
    ∃ final trace, Replay base (returnPC initial) s trace final ∧
      Cursor p initial base (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) final ∧
      final.regs.get? .x20 = some (slotBase p initial i + 448#64) ∧
      final.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      (∀ event ∈ trace, EventInputReadGranted p initial event) ∧
      ∀ r, Discv5.IPLAN.RISCV64.writable r = false → r ≠ .x1 →
        r ≠ .x17 → r ≠ .x20 → r ≠ .x21 → final.regs.get? r = s.regs.get? r := by
  obtain ⟨u, run, atCall, arg, kept⟩ := disabled_scan_lan_to_call_exact entry cursor i state pointer disabled
  have hp := (kept .x20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans pointer
  have hc := (kept .x21 (by decide) (by decide) (by decide) (by decide) (by decide)).trans countReg
  obtain ⟨t, tail, run', atNext, hp', hc', bound, kept'⟩ := slot_lan_nonzero_round_read_grants entry atCall i within count arg hp hc familySame isLAN
  refine ⟨t, _, run.toReplay.append run', atNext, hp', hc', ?_, ?_⟩
  · intro event belongs
    simp only [List.mem_append, List.mem_map] at belongs
    rcases belongs with ⟨obs, present, rfl⟩ | rest
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at present
      rcases present with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp only [EventInputReadGranted]
      all_goals first | (simpa [policyLoan, BitVec.add_assoc] using (fixed_policy_events entry).2.2.2.2.2.1) | (constructor <;> first | (intro a w impossible; cases impossible) | rfl)
    · exact bound event rest
  · intro r hw h1 h17 h20 h21
    have hpc : r ≠ .PC := by intro eq; subst r; cases hw
    have hn : r ≠ .nextPC := by intro eq; subst r; cases hw
    have h5 : r ≠ .x5 := by intro eq; subst r; cases hw
    have h10 : r ≠ .x10 := by intro eq; subst r; cases hw
    exact (kept' r hw h1 h20 h21).trans (kept r hpc hn h17 h5 h10)



theorem active_prefix_match_to_LANpolicy_read_grants {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 54 s)
    (i : Nat) (within : i < slots) (plen excluded : Address) (bits : plen.toNat ≤ 128)
    (slotReg : s.regs.get? .x20 = some (slotBase p initial i))
    (excludedReg : s.regs.get? .x19 = some excluded)
    (candidateReg : s.regs.get? .x9 = some (candidateBase initial))
    (prefixReg : s.regs.get? .x24 = some plen)
    (active : (view p initial).byteAt (slotBase p initial i + 104#64) ≠ 0#8)
    (different : slotBase p initial i ≠ excluded)
    (familySame : mappedBytes (view p initial) (slotBase p initial i + 80#64) 8 =
      mappedBytes (view p initial) (candidateBase initial + 8#64) 8)
    (same : Discv5.Reference.prefixEqual (slot p initial i).endpoint.byte (candidate p initial).byte plen.toNat ≠ 0#64) :
    ∃ final trace, Replay base (returnPC initial) s trace final ∧ Cursor p initial base 65 final ∧
      (∀ event ∈ trace, EventInputReadGranted p initial event) ∧
      ∀ r, Discv5.Model.PrefixEqual.RISCV64.writable r = false → r ≠ .x1 →
        r ≠ .x5 → r ≠ .x6 → final.regs.get? r = s.regs.get? r := by
  obtain ⟨u, run, atPrefix, kept⟩ := active_family_match_to_prefix_exact entry cursor i within excluded slotReg excludedReg candidateReg active different familySame
  have hp := (kept .x20 (by decide) (by decide) (by decide) (by decide)).trans slotReg
  have hc := (kept .x9 (by decide) (by decide) (by decide) (by decide)).trans candidateReg
  have hplen := (kept .x24 (by decide) (by decide) (by decide) (by decide)).trans prefixReg
  obtain ⟨v, tail, run', atResult, result, bound, safety, preserved⟩ := prefix_from_slot_read_grants entry atPrefix i within plen bits hp hc hplen
  have gate := prefix_result_gate entry atResult _ result
  rw [if_neg same] at gate
  let t := advance v (sitePC base 65)
  refine ⟨t, _, run.toReplay.append (run'.append gate.1.toReplay), gate.2, ?_, ?_⟩
  · intro event belongs
    simp only [List.mem_append] at belongs
    rcases belongs with first | middle | last
    · simp only [List.mem_map] at first
      obtain ⟨obs, present, rfl⟩ := first
      simp only [List.mem_cons, List.not_mem_nil, or_false] at present
      rcases present with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp only [EventInputReadGranted]
      all_goals first | exact (fixed_slot_events entry i within).1 | exact (fixed_slot_events entry i within).2.1 | exact (fixed_candidate_events entry).2 | (constructor <;> first | (intro a w impossible; cases impossible) | rfl)
    · apply prefix_setup_events_read_granted tail safety event
      simpa only [List.mem_append] using middle
    · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at last
      subst event
      constructor
      · intro a w impossible; cases impossible
      · rfl
  · intro r hw h1 h5 h6
    have hpc : r ≠ .PC := by intro eq; subst r; cases hw
    have hn : r ≠ .nextPC := by intro eq; subst r; cases hw
    unfold t advance
    repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn]
    exact (preserved r hw h1).trans (kept r hpc hn h5 h6)



theorem active_prefix_nonLAN_round_read_grants {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 54 s)
    (i : Nat) (within : i < slots) (plen excluded total bucketCount bucket count : Address) (bits : plen.toNat ≤ 128)
    (slotReg : s.regs.get? .x20 = some (slotBase p initial i)) (excludedReg : s.regs.get? .x19 = some excluded)
    (candidateReg : s.regs.get? .x9 = some (candidateBase initial)) (prefixReg : s.regs.get? .x24 = some plen)
    (state : s.regs.get? .x25 = some (stateBase p initial)) (totalReg : s.regs.get? .x22 = some total)
    (bucketReg : s.regs.get? .x23 = some bucketCount) (wanted : s.regs.get? .x18 = some bucket)
    (countReg : s.regs.get? .x21 = some count)
    (active : (view p initial).byteAt (slotBase p initial i + 104#64) ≠ 0#8)
    (different : slotBase p initial i ≠ excluded)
    (familySame : mappedBytes (view p initial) (slotBase p initial i + 80#64) 8 = mappedBytes (view p initial) (candidateBase initial + 8#64) 8)
    (same : Discv5.Reference.prefixEqual (slot p initial i).endpoint.byte (candidate p initial).byte plen.toNat ≠ 0#64)
    (disabled : mappedBytes (view p initial) ((stateBase p initial + 0x828#64) + (0 : BitVec 12).signExtend 64) 8 = 0#64)
    (nonLAN : Discv5.IPLAN.reference (slot p initial i).endpoint.family (slot p initial i).endpoint.address = 0#64) :
    let scope := ((view p initial).byteAt (slotBase p initial i + 105#64)).zeroExtend 64
    ∃ final trace, Replay base (returnPC initial) s trace final ∧
      Cursor p initial base (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) final ∧
      final.regs.get? .x20 = some (slotBase p initial i + 448#64) ∧ final.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      final.regs.get? .x22 = some (total + 1#64) ∧ final.regs.get? .x23 = some (bucketCount + if scope = bucket then 1#64 else 0#64) ∧
      (∀ event ∈ trace, EventInputReadGranted p initial event) ∧
      ∀ r, Discv5.Model.PrefixEqual.RISCV64.writable r = false → Discv5.IPLAN.RISCV64.writable r = false → r ≠ .x1 →
        r ≠ .x17 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → final.regs.get? r = s.regs.get? r := by
  obtain ⟨u, tr, run, atPolicy, bound, kept⟩ := active_prefix_match_to_LANpolicy_read_grants entry cursor i within plen excluded bits slotReg excludedReg candidateReg prefixReg active different familySame same
  have hp := (kept .x20 rfl (by decide) (by decide) (by decide)).trans slotReg
  have hc := (kept .x21 rfl (by decide) (by decide) (by decide)).trans countReg
  have hs := (kept .x25 rfl (by decide) (by decide) (by decide)).trans state
  have ht := (kept .x22 rfl (by decide) (by decide) (by decide)).trans totalReg
  have hb := (kept .x23 rfl (by decide) (by decide) (by decide)).trans bucketReg
  have hw := (kept .x18 rfl (by decide) (by decide) (by decide)).trans wanted
  obtain ⟨t, tail, run', atNext, hp', hc', ht', hb', tailBound, kept'⟩ := disabled_scan_nonLAN_round_read_grants entry atPolicy i within total bucketCount bucket count hs hp ht hb hw hc familySame disabled nonLAN
  refine ⟨t, _, run.append run', atNext, hp', hc', ht', hb', ?_, ?_⟩
  · intro event belongs
    simp only [List.mem_append] at belongs
    rcases belongs with first | rest
    · exact bound event first
    · exact tailBound event rest
  · intro r wp wl h1 h17 h20 h21 h22 h23
    have h5 : r ≠ .x5 := by intro eq; subst r; cases wp
    have h6 : r ≠ .x6 := by intro eq; subst r; cases wp
    exact (kept' r wl h1 h17 h20 h21 h22 h23).trans (kept r wp h1 h5 h6)

theorem active_prefix_LAN_round_read_grants {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 54 s)
    (i : Nat) (within : i < slots) (plen excluded count : Address) (bits : plen.toNat ≤ 128)
    (slotReg : s.regs.get? .x20 = some (slotBase p initial i)) (excludedReg : s.regs.get? .x19 = some excluded)
    (candidateReg : s.regs.get? .x9 = some (candidateBase initial)) (prefixReg : s.regs.get? .x24 = some plen)
    (state : s.regs.get? .x25 = some (stateBase p initial)) (countReg : s.regs.get? .x21 = some count)
    (active : (view p initial).byteAt (slotBase p initial i + 104#64) ≠ 0#8) (different : slotBase p initial i ≠ excluded)
    (familySame : mappedBytes (view p initial) (slotBase p initial i + 80#64) 8 = mappedBytes (view p initial) (candidateBase initial + 8#64) 8)
    (same : Discv5.Reference.prefixEqual (slot p initial i).endpoint.byte (candidate p initial).byte plen.toNat ≠ 0#64)
    (disabled : mappedBytes (view p initial) ((stateBase p initial + 0x828#64) + (0 : BitVec 12).signExtend 64) 8 = 0#64)
    (isLAN : Discv5.IPLAN.reference (slot p initial i).endpoint.family (slot p initial i).endpoint.address ≠ 0#64) :
    ∃ final trace, Replay base (returnPC initial) s trace final ∧
      Cursor p initial base (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) final ∧
      final.regs.get? .x20 = some (slotBase p initial i + 448#64) ∧ final.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      (∀ event ∈ trace, EventInputReadGranted p initial event) ∧
      ∀ r, Discv5.Model.PrefixEqual.RISCV64.writable r = false → Discv5.IPLAN.RISCV64.writable r = false → r ≠ .x1 →
        r ≠ .x17 → r ≠ .x20 → r ≠ .x21 → final.regs.get? r = s.regs.get? r := by
  obtain ⟨u, tr, run, atPolicy, bound, kept⟩ := active_prefix_match_to_LANpolicy_read_grants entry cursor i within plen excluded bits slotReg excludedReg candidateReg prefixReg active different familySame same
  have hp := (kept .x20 rfl (by decide) (by decide) (by decide)).trans slotReg
  have hc := (kept .x21 rfl (by decide) (by decide) (by decide)).trans countReg
  have hs := (kept .x25 rfl (by decide) (by decide) (by decide)).trans state
  obtain ⟨t, tail, run', atNext, hp', hc', tailBound, kept'⟩ := disabled_scan_LAN_round_read_grants entry atPolicy i within count hs hp hc familySame disabled isLAN
  refine ⟨t, _, run.append run', atNext, hp', hc', ?_, ?_⟩
  · intro event belongs
    simp only [List.mem_append] at belongs
    rcases belongs with first | rest
    · exact bound event first
    · exact tailBound event rest
  · intro r wp wl h1 h17 h20 h21
    have h5 : r ≠ .x5 := by intro eq; subst r; cases wp
    have h6 : r ≠ .x6 := by intro eq; subst r; cases wp
    exact (kept' r wl h1 h17 h20 h21).trans (kept r wp h1 h5 h6)



theorem map_caller_read_grants {p : Placement} {s : Machine} {trace : List Discv5.Bucket.RISCV64.Access}
    (safe : ∀ event ∈ trace, InputReadGranted p s event) :
    ∀ event ∈ trace.map Event.caller, EventInputReadGranted p s event := by
  intro event belongs
  simp only [List.mem_map] at belongs
  obtain ⟨obs, present, rfl⟩ := belongs
  exact safe obs present

theorem scan_round_read_grants {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 54 s)
    (i : Nat) (within : i < slots) (plen excluded bucket count total bucketCount : Address)
    (bits : plen.toNat ≤ 128) (hprefix : (policy p initial).prefix (candidate p initial) = plen.toNat)
    (slotReg : s.regs.get? .x20 = some (slotBase p initial i)) (excludedReg : s.regs.get? .x19 = some excluded)
    (candidateReg : s.regs.get? .x9 = some (candidateBase initial)) (prefixReg : s.regs.get? .x24 = some plen)
    (state : s.regs.get? .x25 = some (stateBase p initial)) (wanted : s.regs.get? .x18 = some bucket)
    (countReg : s.regs.get? .x21 = some count) (totalReg : s.regs.get? .x22 = some total)
    (bucketReg : s.regs.get? .x23 = some bucketCount) :
    ∃ t trace, Replay base (returnPC initial) s trace t ∧ (∀ event ∈ trace, EventInputReadGranted p initial event) ∧ RoundResult p initial s base i excluded bucket count total bucketCount t := by
  by_cases active : (view p initial).byteAt (slotBase p initial i + 104#64) = 0#8
  · obtain ⟨t, run, atNext, hp, hc, kept⟩ := inactive_slot_round_exact entry cursor i within count slotReg countReg active
    have miss := slot_hit_inactive i excluded active
    refine ⟨t, _, run.toReplay, (map_caller_read_grants (inactive_round_trace_safety entry i within)), round_skip miss atNext hp hc ?_ ?_ ?_⟩
    · exact (kept .x22 (by decide) (by decide) (by decide) (by decide) (by decide)).trans totalReg
    · exact (kept .x23 (by decide) (by decide) (by decide) (by decide) (by decide)).trans bucketReg
    · intro r wp wl h1 h17 h20 h21 h22 h23
      have hpc : r ≠ .PC := by intro eq; subst r; cases wp
      have hn : r ≠ .nextPC := by intro eq; subst r; cases wp
      have h5 : r ≠ .x5 := by intro eq; subst r; cases wp
      exact kept r hpc hn h5 h20 h21
  · by_cases excludedEq : slotBase p initial i = excluded
    · have hex : s.regs.get? .x19 = some (slotBase p initial i) := by simpa [excludedEq] using excludedReg
      obtain ⟨t, run, atNext, hp, hc, kept⟩ := excluded_slot_round_exact entry cursor i within count slotReg hex countReg active
      have miss : slotMatches (policy p initial) (candidate p initial) excluded (slot p initial i) = false := by
        rw [← excludedEq]
        exact slot_hit_excluded i
      refine ⟨t, _, run.toReplay, (map_caller_read_grants (excluded_round_trace_safety entry i within)), round_skip miss atNext hp hc ?_ ?_ ?_⟩
      · exact (kept .x22 (by decide) (by decide) (by decide) (by decide) (by decide)).trans totalReg
      · exact (kept .x23 (by decide) (by decide) (by decide) (by decide) (by decide)).trans bucketReg
      · intro r wp wl h1 h17 h20 h21 h22 h23
        have hpc : r ≠ .PC := by intro eq; subst r; cases wp
        have hn : r ≠ .nextPC := by intro eq; subst r; cases wp
        have h5 : r ≠ .x5 := by intro eq; subst r; cases wp
        exact kept r hpc hn h5 h20 h21
    · by_cases familyEq : (slot p initial i).endpoint.family = (candidate p initial).family
      · have familySame := (slot_hit_family_bridge i).mp familyEq
        by_cases prefixEq : Discv5.Reference.prefixEqual (slot p initial i).endpoint.byte (candidate p initial).byte plen.toNat = 0#64
        · obtain ⟨t, childTrace, run, atNext, hp, hc, bound, safe, kept⟩ := active_prefix_mismatch_round_read_grants entry cursor i within plen count excluded bits slotReg excludedReg candidateReg prefixReg countReg active excludedEq familySame prefixEq
          have miss := slot_hit_prefix_mismatch i excluded plen hprefix prefixEq
          refine ⟨t, _, run, (prefix_mismatch_events_read_granted entry i within childTrace safe), round_skip miss atNext hp hc ?_ ?_ ?_⟩
          · exact (kept .x22 rfl (by decide) (by decide) (by decide) (by decide) (by decide)).trans totalReg
          · exact (kept .x23 rfl (by decide) (by decide) (by decide) (by decide) (by decide)).trans bucketReg
          · intro r wp wl h1 h17 h20 h21 h22 h23
            have h5 : r ≠ .x5 := by intro eq; subst r; cases wp
            have h6 : r ≠ .x6 := by intro eq; subst r; cases wp
            exact kept r wp h1 h5 h6 h20 h21
        · by_cases policyZero : mappedBytes (view p initial) ((stateBase p initial + 0x828#64) + (0 : BitVec 12).signExtend 64) 8 = 0#64
          · by_cases lanZero : Discv5.IPLAN.reference (slot p initial i).endpoint.family (slot p initial i).endpoint.address = 0#64
            · have nonlan : (slot p initial i).endpoint.isLAN = false := by
                unfold Endpoint.isLAN
                rw [lanZero]
                rfl
              have hit := slot_hit_match i excluded plen hprefix active excludedEq familyEq prefixEq (.inr nonlan)
              obtain ⟨t, trace, run, atNext, hp, hc, ht, hb, bound, kept⟩ := active_prefix_nonLAN_round_read_grants entry cursor i within plen excluded total bucketCount bucket count bits slotReg excludedReg candidateReg prefixReg state totalReg bucketReg wanted countReg active excludedEq familySame prefixEq policyZero lanZero
              exact ⟨t, trace, run, bound, round_hit hit atNext hp hc ht hb kept⟩
            · have disabled : (policy p initial).limitLAN = false := by
                rw [slot_lan_flag, policyZero]
                rfl
              have miss := slot_hit_LAN i excluded plen hprefix disabled lanZero
              obtain ⟨t, trace, run, atNext, hp, hc, bound, kept⟩ := active_prefix_LAN_round_read_grants entry cursor i within plen excluded count bits slotReg excludedReg candidateReg prefixReg state countReg active excludedEq familySame prefixEq policyZero lanZero
              refine ⟨t, trace, run, bound, round_skip miss atNext hp hc ?_ ?_ ?_⟩
              · exact (kept .x22 rfl rfl (by decide) (by decide) (by decide) (by decide)).trans totalReg
              · exact (kept .x23 rfl rfl (by decide) (by decide) (by decide) (by decide)).trans bucketReg
              · intro r wp wl h1 h17 h20 h21 h22 h23
                exact kept r wp wl h1 h17 h20 h21
          · have enabled : (policy p initial).limitLAN = true := by
              rw [slot_lan_flag]
              simpa using policyZero
            have hit := slot_hit_match i excluded plen hprefix active excludedEq familyEq prefixEq (.inl enabled)
            obtain ⟨t, trace, run, atNext, hp, hc, ht, hb, bound, kept⟩ := active_prefix_match_enabled_round_read_grants entry cursor i within plen total bucketCount bucket count excluded bits slotReg excludedReg candidateReg prefixReg countReg state totalReg bucketReg wanted active excludedEq familySame prefixEq policyZero
            refine ⟨t, trace, run, bound, round_hit hit atNext hp hc ht hb ?_⟩
            intro r wp wl h1 h17 h20 h21 h22 h23
            have h5 : r ≠ .x5 := by intro eq; subst r; cases wp
            have h6 : r ≠ .x6 := by intro eq; subst r; cases wp
            exact kept r wp h1 h5 h6 h17 h20 h21 h22 h23
      · have familyDifferent : mappedBytes (view p initial) (slotBase p initial i + 80#64) 8 ≠ mappedBytes (view p initial) (candidateBase initial + 8#64) 8 := fun h => familyEq ((slot_hit_family_bridge i).mpr h)
        obtain ⟨t, run, atNext, hp, hc, kept⟩ := active_family_mismatch_round_exact entry cursor i within count excluded slotReg excludedReg candidateReg countReg active excludedEq familyDifferent
        have miss := slot_hit_family_mismatch i excluded familyEq
        refine ⟨t, _, run.toReplay, (map_caller_read_grants (active_family_mismatch_trace_safety entry i within)), round_skip miss atNext hp hc ?_ ?_ ?_⟩
        · exact (kept .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans totalReg
        · exact (kept .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans bucketReg
        · intro r wp wl h1 h17 h20 h21 h22 h23
          have hpc : r ≠ .PC := by intro eq; subst r; cases wp
          have hn : r ≠ .nextPC := by intro eq; subst r; cases wp
          have h5 : r ≠ .x5 := by intro eq; subst r; cases wp
          have h6 : r ≠ .x6 := by intro eq; subst r; cases wp
          exact kept r hpc hn h5 h6 h20 h21


theorem scan_loop_read_grants {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (i n : Nat) (positive : 0 < n) (bound : i + n ≤ slots)
    (plen excluded bucket total bucketCount : Address) (bits : plen.toNat ≤ 128)
    (hprefix : (policy p initial).prefix (candidate p initial) = plen.toNat)
    (cursor : Cursor p initial base 54 s)
    (slotReg : s.regs.get? .x20 = some (slotBase p initial i)) (excludedReg : s.regs.get? .x19 = some excluded)
    (candidateReg : s.regs.get? .x9 = some (candidateBase initial)) (prefixReg : s.regs.get? .x24 = some plen)
    (state : s.regs.get? .x25 = some (stateBase p initial)) (wanted : s.regs.get? .x18 = some bucket)
    (countReg : s.regs.get? .x21 = some (BitVec.ofNat 64 n)) (totalReg : s.regs.get? .x22 = some total)
    (bucketReg : s.regs.get? .x23 = some bucketCount) :
    ∃ t trace, Replay base (returnPC initial) s trace t ∧ (∀ event ∈ trace, EventInputReadGranted p initial event) ∧ Cursor p initial base 80 t ∧
      t.regs.get? .x22 = some (scanWords p initial excluded bucket i n total bucketCount).1 ∧
      t.regs.get? .x23 = some (scanWords p initial excluded bucket i n total bucketCount).2 ∧ LoopKept s t := by
  induction n generalizing i s total bucketCount with
  | zero => omega
  | succ n ih =>
    have within : i < slots := by omega
    obtain ⟨u, trace, run, roundBound, atNext, hp, hc, ht, hb, kept⟩ :=
      scan_round_read_grants entry cursor i within plen excluded bucket (BitVec.ofNat 64 (n + 1)) total bucketCount bits hprefix
        slotReg excludedReg candidateReg prefixReg state wanted countReg totalReg bucketReg
    rw [scan_count_decrement] at atNext hc
    rw [scan_pointer_next] at hp
    let next := scanWordStep p initial excluded bucket i total bucketCount
    have ht' : u.regs.get? .x22 = some next.1 := by
      cases h : slotMatches (policy p initial) (candidate p initial) excluded (slot p initial i) <;>
        simpa only [next, scanWordStep, h, Bool.false_eq_true, if_false, if_true] using ht
    have hb' : u.regs.get? .x23 = some next.2 := by
      cases h : slotMatches (policy p initial) (candidate p initial) excluded (slot p initial i) <;>
        simpa only [next, scanWordStep, h, Bool.false_eq_true, if_false, if_true] using hb
    by_cases final : n = 0
    · subst n
      change Cursor p initial base 80 u at atNext
      refine ⟨u, trace, run, roundBound, atNext, ?_, ?_, kept⟩
      · simpa only [scanWords, next] using ht'
      · simpa only [scanWords, next] using hb'
    · have npos : 0 < n := by omega
      have small : n < 2^64 := by unfold slots at bound; omega
      have nz : BitVec.ofNat 64 n ≠ 0#64 := by
        intro eq
        have nat := congrArg BitVec.toNat eq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at nat
        omega
      rw [if_neg nz] at atNext
      have ex := (kept .x19 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans excludedReg
      have ca := (kept .x9 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans candidateReg
      have pr := (kept .x24 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans prefixReg
      have st := (kept .x25 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans state
      have bu := (kept .x18 rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans wanted
      obtain ⟨t, tail, run', tailBound, endCursor, endTotal, endBucket, endKept⟩ := ih (i + 1) (by omega) (by omega)
        next.1 next.2 atNext hp ex ca pr st bu hc ht' hb'
      refine ⟨t, trace ++ tail, run.append run', (by intro event belongs; simp only [List.mem_append] at belongs; rcases belongs with first | rest; exact roundBound event first; exact tailBound event rest), endCursor, ?_, ?_, kept.trans endKept⟩
      · simpa only [scanWords, next] using endTotal
      · simpa only [scanWords, next] using endBucket


theorem scan_reference_loop_read_grants {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (plen excluded bucket : Address) (bits : plen.toNat ≤ 128)
    (hprefix : (policy p initial).prefix (candidate p initial) = plen.toNat)
    (cursor : Cursor p initial base 54 s)
    (slotReg : s.regs.get? .x20 = some (tableBase p initial)) (excludedReg : s.regs.get? .x19 = some excluded)
    (candidateReg : s.regs.get? .x9 = some (candidateBase initial)) (prefixReg : s.regs.get? .x24 = some plen)
    (state : s.regs.get? .x25 = some (stateBase p initial)) (wanted : s.regs.get? .x18 = some bucket)
    (countReg : s.regs.get? .x21 = some 442#64) (totalReg : s.regs.get? .x22 = some 0#64)
    (bucketReg : s.regs.get? .x23 = some 0#64) :
    ∃ t trace, Replay base (returnPC initial) s trace t ∧ (∀ event ∈ trace, EventInputReadGranted p initial event) ∧ Cursor p initial base 80 t ∧
      t.regs.get? .x22 = some (BitVec.ofNat 64 (referenceCounts p initial excluded bucket).1) ∧
      t.regs.get? .x23 = some (BitVec.ofNat 64 (referenceCounts p initial excluded bucket).2) ∧ LoopKept s t := by
  have ptr : s.regs.get? .x20 = some (slotBase p initial 0) := by simpa [slotBase] using slotReg
  obtain ⟨t, trace, run, bound, atEnd, ht, hb, kept⟩ := scan_loop_read_grants entry 0 slots (by decide) (by decide)
    plen excluded bucket 0#64 0#64 bits hprefix cursor ptr excludedReg candidateReg prefixReg state wanted countReg totalReg bucketReg
  rw [scan_words_reference_counts] at ht hb
  exact ⟨t, trace, run, bound, atEnd, ht, hb, kept⟩


end Discv5.IPFits.RISCV64
