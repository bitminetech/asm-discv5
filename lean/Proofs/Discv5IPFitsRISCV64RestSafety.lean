import Proofs.Discv5IPFitsRISCV64AccessSafety
import Proofs.Discv5IPFitsRISCV64RestTrace

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
namespace Discv5.IPFits.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

theorem table_limit_path_read_grants {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 81 s)
    (state : s.regs.get? .x25 = some (stateBase p initial)) (count : Address)
    (countReg : s.regs.get? .x22 = some count) :
    let limit := mappedBytes (view p initial) ((stateBase p initial + 0x810#64) + (0 : BitVec 12).signExtend 64) 8
    let next : Index := if limit = 0#64 then 87 else if limit.toNat ≤ count.toNat then 94 else 87
    ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧ Cursor p initial base next t ∧ (∀ event ∈ trace, InputReadGranted p initial event) ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x17 → r ≠ .x5 → t.regs.get? r = s.regs.get? r := by
  obtain ⟨u, run, atLoad, addr, _, kept⟩ := table_limit_address_exact entry cursor state
  let limit := mappedBytes (view p initial) ((stateBase p initial + 0x810#64) + (0 : BitVec 12).signExtend 64) 8
  let v := advanceData u (sitePC base 85) .x5 limit
  have load := read_table_limit entry atLoad addr
  have hl : v.regs.get? .x5 = some limit := written_value _ _ (by decide)
  have gate := table_limit_zero_gate entry load.2 limit hl
  have keepV (r : Register) (hpc : r ≠ .PC) (hn : r ≠ .nextPC) (h17 : r ≠ .x17) (h5 : r ≠ .x5) :
      v.regs.get? r = s.regs.get? r := by
    unfold v advanceData
    repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h5]
    exact kept r hpc hn h17
  change ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧
    Cursor p initial base (if limit = 0#64 then 87 else if limit.toNat ≤ count.toNat then 94 else 87) t ∧ (∀ event ∈ trace, InputReadGranted p initial event) ∧
    ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x17 → r ≠ .x5 → t.regs.get? r = s.regs.get? r
  by_cases zero : limit = 0#64
  · rw [if_pos zero] at gate
    let t := advance v (sitePC base 87)
    refine ⟨t, _, run.append (load.1.append gate.1), ?_, ?_, ?_⟩
    · simpa only [if_pos zero] using gate.2
    · intro event belongs
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at belongs
      rcases belongs with rfl | rfl | rfl | rfl | rfl
      all_goals first | (simpa [policyLoan, BitVec.add_assoc] using (fixed_policy_events entry).2.2.2.2.2.2.1) | (simpa [policyLoan, BitVec.add_assoc] using (fixed_policy_events entry).2.2.2.2.2.2.2) | (constructor <;> first | (intro a w impossible; cases impossible) | rfl)
    · intro r hpc hn h17 h5
      unfold t advance
      repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn]
      exact keepV r hpc hn h17 h5
  · rw [if_neg zero] at gate
    let w := advance v (sitePC base 86)
    have keepW (r : Register) (hpc : r ≠ .PC) (hn : r ≠ .nextPC) (h17 : r ≠ .x17) (h5 : r ≠ .x5) :
        w.regs.get? r = s.regs.get? r := by
      unfold w advance
      repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn]
      exact keepV r hpc hn h17 h5
    have hc : w.regs.get? .x22 = some count :=
      (keepW .x22 (by decide) (by decide) (by decide) (by decide)).trans countReg
    have hl' : w.regs.get? .x5 = some limit := by
      unfold w advance
      repeat rw [read_put_other _ _ _ _ (by decide)]
      exact hl
    have compare := table_limit_compare entry gate.2 count limit hc hl'
    let t := advance w (sitePC base (if limit.toNat ≤ count.toNat then 94 else 87))
    refine ⟨t, _, run.append (load.1.append (gate.1.append compare.1)), ?_, ?_, ?_⟩
    · simpa only [if_neg zero] using compare.2
    · intro event belongs
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at belongs
      rcases belongs with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | (simpa [policyLoan, BitVec.add_assoc] using (fixed_policy_events entry).2.2.2.2.2.2.1) | (simpa [policyLoan, BitVec.add_assoc] using (fixed_policy_events entry).2.2.2.2.2.2.2) | (constructor <;> first | (intro a w impossible; cases impossible) | rfl)
    · intro r hpc hn h17 h5
      unfold t advance
      repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn]
      exact keepW r hpc hn h17 h5


theorem bucket_limit_path_read_grants {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 87 s)
    (state : s.regs.get? .x25 = some (stateBase p initial)) (count : Address)
    (countReg : s.regs.get? .x23 = some count) :
    let limit := mappedBytes (view p initial) (((policyLoan p initial).base) + (0 : BitVec 12).signExtend 64) 8
    let next : Index := if limit = 0#64 then 93 else if limit.toNat ≤ count.toNat then 94 else 93
    ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧ Cursor p initial base next t ∧ (∀ event ∈ trace, InputReadGranted p initial event) ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x17 → r ≠ .x5 → t.regs.get? r = s.regs.get? r := by
  obtain ⟨u, run, atLoad, addr, _, kept⟩ := bucket_limit_address_exact entry cursor state
  let limit := mappedBytes (view p initial) (((policyLoan p initial).base) + (0 : BitVec 12).signExtend 64) 8
  let v := advanceData u (sitePC base 91) .x5 limit
  have load := read_bucket_limit entry atLoad addr
  have hl : v.regs.get? .x5 = some limit := written_value _ _ (by decide)
  have gate := bucket_limit_zero_gate entry load.2 limit hl
  have keepV (r : Register) (hpc : r ≠ .PC) (hn : r ≠ .nextPC) (h17 : r ≠ .x17) (h5 : r ≠ .x5) :
      v.regs.get? r = s.regs.get? r := by
    unfold v advanceData
    repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h5]
    exact kept r hpc hn h17
  change ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧
    Cursor p initial base (if limit = 0#64 then 93 else if limit.toNat ≤ count.toNat then 94 else 93) t ∧ (∀ event ∈ trace, InputReadGranted p initial event) ∧
    ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x17 → r ≠ .x5 → t.regs.get? r = s.regs.get? r
  by_cases zero : limit = 0#64
  · rw [if_pos zero] at gate
    let t := advance v (sitePC base 93)
    refine ⟨t, _, run.append (load.1.append gate.1), ?_, ?_, ?_⟩
    · simpa only [if_pos zero] using gate.2
    · intro event belongs
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at belongs
      rcases belongs with rfl | rfl | rfl | rfl | rfl
      all_goals first | (simpa [policyLoan, BitVec.add_assoc] using (fixed_policy_events entry).2.2.2.2.2.2.1) | (simpa [policyLoan, BitVec.add_assoc] using (fixed_policy_events entry).2.2.2.2.2.2.2) | (constructor <;> first | (intro a w impossible; cases impossible) | rfl)
    · intro r hpc hn h17 h5
      unfold t advance
      repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn]
      exact keepV r hpc hn h17 h5
  · rw [if_neg zero] at gate
    let w := advance v (sitePC base 92)
    have keepW (r : Register) (hpc : r ≠ .PC) (hn : r ≠ .nextPC) (h17 : r ≠ .x17) (h5 : r ≠ .x5) :
        w.regs.get? r = s.regs.get? r := by
      unfold w advance
      repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn]
      exact keepV r hpc hn h17 h5
    have hc : w.regs.get? .x23 = some count :=
      (keepW .x23 (by decide) (by decide) (by decide) (by decide)).trans countReg
    have hl' : w.regs.get? .x5 = some limit := by
      unfold w advance
      repeat rw [read_put_other _ _ _ _ (by decide)]
      exact hl
    have compare := bucket_limit_compare entry gate.2 count limit hc hl'
    let t := advance w (sitePC base (if limit.toNat ≤ count.toNat then 94 else 93))
    refine ⟨t, _, run.append (load.1.append (gate.1.append compare.1)), ?_, ?_, ?_⟩
    · simpa only [if_neg zero] using compare.2
    · intro event belongs
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at belongs
      rcases belongs with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | (simpa [policyLoan, BitVec.add_assoc] using (fixed_policy_events entry).2.2.2.2.2.2.1) | (simpa [policyLoan, BitVec.add_assoc] using (fixed_policy_events entry).2.2.2.2.2.2.2) | (constructor <;> first | (intro a w impossible; cases impossible) | rfl)
    · intro r hpc hn h17 h5
      unfold t advance
      repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn]
      exact keepW r hpc hn h17 h5



theorem limits_exit_granted {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 80 s)
    (state : s.regs.get? .x25 = some (stateBase p initial)) (count bucketCount : Address)
    (countReg : s.regs.get? .x22 = some count) (bucketReg : s.regs.get? .x23 = some bucketCount) :
    ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧ (∀ event ∈ trace.map Event.caller, EventGranted p initial event) ∧ Frame p initial t ∧
      t.regs.get? .PC = some (returnPC initial) ∧
      t.regs.get? .x10 = some (if acceptsLimit (policy p initial).tableLimit count &&
        acceptsLimit (policy p initial).bucketLimit bucketCount then 1#64 else 0#64) ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr t i = Discv5.Bucket.RISCV64.savedGpr initial i) := by
  let u := advanceData s (sitePC base 81) .x10 0#64
  have first := limit_result_default entry cursor
  have hs : u.regs.get? .x25 = some (stateBase p initial) := written_read _ _ (by decide) (by decide) (by decide) state
  have hc : u.regs.get? .x22 = some count := written_read _ _ (by decide) (by decide) (by decide) countReg
  have hb : u.regs.get? .x23 = some bucketCount := written_read _ _ (by decide) (by decide) (by decide) bucketReg
  have hr : u.regs.get? .x10 = some 0#64 := written_value _ _ (by decide)
  let table := (policy p initial).tableLimit
  let bucket := (policy p initial).bucketLimit
  obtain ⟨v, tableTrace, tableRun, tableCursor, tableBound, tableKept⟩ := table_limit_path_read_grants entry first.2 hs count hc
  rw [show (stateBase p initial + 0x810#64) + (0 : BitVec 12).signExtend 64 = stateBase p initial + 0x810#64 from BitVec.add_zero _] at tableCursor
  change Cursor p initial base (if table = 0#64 then 87 else if table.toNat ≤ count.toNat then 94 else 87) v at tableCursor
  rw [limit_next] at tableCursor
  have vr : v.regs.get? .x10 = some 0#64 := (tableKept .x10 (by decide) (by decide) (by decide) (by decide)).trans hr
  by_cases okTable : acceptsLimit table count = true
  · rw [okTable] at tableCursor
    have vs : v.regs.get? .x25 = some (stateBase p initial) := (tableKept .x25 (by decide) (by decide) (by decide) (by decide)).trans hs
    have vb : v.regs.get? .x23 = some bucketCount := (tableKept .x23 (by decide) (by decide) (by decide) (by decide)).trans hb
    obtain ⟨w, bucketTrace, bucketRun, bucketCursor, bucketBound, bucketKept⟩ := bucket_limit_path_read_grants entry tableCursor vs bucketCount vb
    rw [show (policyLoan p initial).base + (0 : BitVec 12).signExtend 64 = (policyLoan p initial).base from BitVec.add_zero _] at bucketCursor
    change Cursor p initial base (if bucket = 0#64 then 93 else if bucket.toNat ≤ bucketCount.toNat then 94 else 93) w at bucketCursor
    rw [bucket_next] at bucketCursor
    have wr : w.regs.get? .x10 = some 0#64 := (bucketKept .x10 (by decide) (by decide) (by decide) (by decide)).trans vr
    by_cases okBucket : acceptsLimit bucket bucketCount = true
    · rw [okBucket] at bucketCursor
      obtain ⟨t, exit, frame, pc, value, sp, saved⟩ := disabled_exit_exact entry bucketCursor
      refine ⟨t, _, first.1.append (tableRun.append (bucketRun.append exit)), ?_, frame, pc, ?_, sp, saved⟩
      · intro event belongs
        simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at belongs
        rcases belongs with rfl | fromTable | fromBucket | rfl | fromExit
        · constructor
          · intro a w impossible; cases impossible
          · intro a w impossible; cases impossible

        · exact input_read_granted_is_granted (map_caller_read_grants tableBound event fromTable)
        · exact input_read_granted_is_granted (map_caller_read_grants bucketBound event fromBucket)
        · constructor
          · intro a w impossible; cases impossible
          · intro a w impossible; cases impossible
        · exact exit_events_granted entry event fromExit
      · change t.regs.get? .x10 = some (if acceptsLimit table count && acceptsLimit bucket bucketCount then 1#64 else 0#64)
        simpa only [okTable, okBucket, Bool.true_and, if_true] using value
    · have bad : acceptsLimit bucket bucketCount = false := by cases h : acceptsLimit bucket bucketCount with
        | false => rfl
        | true => exact False.elim (okBucket h)
      rw [bad] at bucketCursor
      obtain ⟨t, exit, frame, pc, value, sp, saved⟩ := rejected_exit_exact entry bucketCursor wr
      refine ⟨t, _, first.1.append (tableRun.append (bucketRun.append exit)), ?_, frame, pc, ?_, sp, saved⟩
      · intro event belongs
        simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at belongs
        rcases belongs with rfl | fromTable | fromBucket | fromExit
        · constructor
          · intro a w impossible; cases impossible
          · intro a w impossible; cases impossible

        · exact input_read_granted_is_granted (map_caller_read_grants tableBound event fromTable)
        · exact input_read_granted_is_granted (map_caller_read_grants bucketBound event fromBucket)
        · exact exit_events_granted entry event fromExit
      · change t.regs.get? .x10 = some (if acceptsLimit table count && acceptsLimit bucket bucketCount then 1#64 else 0#64)
        simpa only [okTable, bad, Bool.true_and, Bool.false_eq_true, if_false] using value
  · have bad : acceptsLimit table count = false := by cases h : acceptsLimit table count with
      | false => rfl
      | true => exact False.elim (okTable h)
    rw [bad] at tableCursor
    obtain ⟨t, exit, frame, pc, value, sp, saved⟩ := rejected_exit_exact entry tableCursor vr
    refine ⟨t, _, first.1.append (tableRun.append exit), ?_, frame, pc, ?_, sp, saved⟩
    · intro event belongs
      simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at belongs
      rcases belongs with rfl | fromTable | fromExit
      · constructor
        · intro a w impossible; cases impossible
        · intro a w impossible; cases impossible
      · exact input_read_granted_is_granted (map_caller_read_grants tableBound event fromTable)
      · exact exit_events_granted entry event fromExit
    · change t.regs.get? .x10 = some (if acceptsLimit table count && acceptsLimit bucket bucketCount then 1#64 else 0#64)
      simpa only [bad, Bool.false_and, Bool.false_eq_true, if_false] using value



theorem scan_reference_exit_granted {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (plen excluded bucket : Address) (bits : plen.toNat ≤ 128)
    (hprefix : (policy p initial).prefix (candidate p initial) = plen.toNat)
    (cursor : Cursor p initial base 54 s)
    (slotReg : s.regs.get? .x20 = some (tableBase p initial)) (excludedReg : s.regs.get? .x19 = some excluded)
    (candidateReg : s.regs.get? .x9 = some (candidateBase initial)) (prefixReg : s.regs.get? .x24 = some plen)
    (state : s.regs.get? .x25 = some (stateBase p initial)) (wanted : s.regs.get? .x18 = some bucket)
    (countReg : s.regs.get? .x21 = some 442#64) (totalReg : s.regs.get? .x22 = some 0#64)
    (bucketReg : s.regs.get? .x23 = some 0#64) :
    ∃ t trace, Replay base (returnPC initial) s trace t ∧ (∀ event ∈ trace, EventGranted p initial event) ∧ Frame p initial t ∧
      t.regs.get? .PC = some (returnPC initial) ∧
      t.regs.get? .x10 = some (if within (policy p initial) (referenceCounts p initial excluded bucket) then 1#64 else 0#64) ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr t i = Discv5.Bucket.RISCV64.savedGpr initial i) := by
  obtain ⟨u, scanTrace, scanRun, scanBound, scanCursor, total, sub, kept⟩ :=
    scan_reference_loop_read_grants entry plen excluded bucket bits hprefix cursor slotReg excludedReg candidateReg prefixReg state wanted countReg totalReg bucketReg
  have us : u.regs.get? .x25 = some (stateBase p initial) := (kept .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans state
  obtain ⟨t, exitTrace, exitRun, exitBound, frame, pc, value, sp, saved⟩ := limits_exit_granted entry scanCursor us _ _ total sub
  refine ⟨t, _, scanRun.append exitRun.toReplay, (by
    intro event belongs
    simp only [List.mem_append] at belongs
    rcases belongs with fromScan | fromExit
    · exact input_read_granted_is_granted (scanBound event fromScan)
    · exact exitBound event fromExit), frame, pc, ?_, sp, saved⟩
  simpa only [limits_reference] using value


theorem select_prefix_read_grants {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 38 s)
    (state : s.regs.get? .x25 = some (stateBase p initial))
    (family : s.regs.get? .x5 = some (candidate p initial).family) :
    ∃ t trace plen, BodyReplay base (returnPC initial) s trace t ∧ Cursor p initial base 48 t ∧ (∀ event ∈ trace, InputReadGranted p initial event) ∧
      t.regs.get? .x24 = some plen ∧ (policy p initial).prefix (candidate p initial) = plen.toNat ∧
      SelectKept s t := by
  obtain ⟨u, run, atLoad, ptr, fam, kept⟩ := policy_prefix4_address_exact entry cursor state
  let plen4 := mappedBytes (view p initial) ((stateBase p initial + 0x818#64) + (0 : BitVec 12).signExtend 64) 8
  let v := advanceData u (sitePC base 42) .x24 plen4
  have load := read_policy_prefix4 entry atLoad ptr
  have vf : v.regs.get? .x5 = some (candidate p initial).family :=
    written_read _ _ (by decide) (by decide) (by decide) (fam.trans family)
  let w := advanceData v (sitePC base 43) .x6 4#64
  have constant := family_constant entry load.2
  have wf : w.regs.get? .x5 = some (candidate p initial).family := written_read _ _ (by decide) (by decide) (by decide) vf
  have gate := family_gate entry constant.2 _ wf (written_value _ _ (by decide))
  let f := (candidate p initial).family
  by_cases is4 : f = 4#64
  · rw [if_pos is4] at gate
    let z := advance w (sitePC base 48)
    refine ⟨z, _, plen4, run.append (load.1.append (constant.1.append gate.1)), gate.2, ?_, ?_, ?_, ?_⟩
    · intro event belongs
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at belongs
      rcases belongs with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | (simpa [policyLoan, BitVec.add_assoc] using (fixed_policy_events entry).2.2.2.1) | (simpa [policyLoan, BitVec.add_assoc] using (fixed_policy_events entry).2.2.2.2.1) | (constructor <;> first | (intro a w impossible; cases impossible) | rfl)
    · unfold z w advance advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      exact written_value _ _ (by decide)
    · have eq : plen4 = (policy p initial).ipv4Prefix := by
        unfold plen4
        rw [show (stateBase p initial + 0x818#64) + (0 : BitVec 12).signExtend 64 = stateBase p initial + 0x818#64 from BitVec.add_zero _]
        rfl
      exact (chosen4 _ _ is4).trans (congrArg BitVec.toNat eq.symm)
    · intro r hpc hn h5 h6 h17 h24
      unfold z w v advance advanceData
      repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h6] | rw [read_put_other _ _ _ _ h24]
      exact kept r hpc hn h17
  · rw [if_neg is4] at gate
    let z := advance w (sitePC base 44)
    have zs : z.regs.get? .x25 = some (stateBase p initial) := by
      unfold z w v advance advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      exact (kept .x25 (by decide) (by decide) (by decide)).trans state
    obtain ⟨a, run6, atLoad6, ptr6, _, kept6⟩ := policy_prefix6_address_exact entry gate.2 zs
    let plen6 := mappedBytes (view p initial) ((stateBase p initial + 0x820#64) + (0 : BitVec 12).signExtend 64) 8
    let b := advanceData a (sitePC base 48) .x24 plen6
    have load6 := read_policy_prefix6 entry atLoad6 ptr6
    refine ⟨b, _, plen6, run.append (load.1.append (constant.1.append (gate.1.append (run6.append load6.1)))), load6.2, ?_, written_value _ _ (by decide), ?_, ?_⟩
    · intro event belongs
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at belongs
      rcases belongs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | (simpa [policyLoan, BitVec.add_assoc] using (fixed_policy_events entry).2.2.2.1) | (simpa [policyLoan, BitVec.add_assoc] using (fixed_policy_events entry).2.2.2.2.1) | (constructor <;> first | (intro a w impossible; cases impossible) | rfl)
    · have eq : plen6 = (policy p initial).ipv6Prefix := by
        unfold plen6
        rw [show (stateBase p initial + 0x820#64) + (0 : BitVec 12).signExtend 64 = stateBase p initial + 0x820#64 from BitVec.add_zero _]
        rfl
      exact (chosen6 _ _ is4).trans (congrArg BitVec.toNat eq.symm)
    · intro r hpc hn h5 h6 h17 h24
      unfold b advanceData
      repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h24]
      rw [kept6 r hpc hn h17]
      unfold advance advanceData
      repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h6] | rw [read_put_other _ _ _ _ h24]
      exact kept r hpc hn h17


theorem family_scan_exit_granted {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (excluded bucket : Address) (cursor : Cursor p initial base 38 s)
    (state : s.regs.get? .x25 = some (stateBase p initial))
    (family : s.regs.get? .x5 = some (candidate p initial).family)
    (excludedReg : s.regs.get? .x19 = some excluded)
    (candidateReg : s.regs.get? .x9 = some (candidateBase initial))
    (wanted : s.regs.get? .x18 = some bucket) :
    ∃ t trace, Replay base (returnPC initial) s trace t ∧ (∀ event ∈ trace, EventGranted p initial event) ∧ Frame p initial t ∧
      t.regs.get? .PC = some (returnPC initial) ∧
      t.regs.get? .x10 = some (if within (policy p initial) (referenceCounts p initial excluded bucket) then 1#64 else 0#64) ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr t i = Discv5.Bucket.RISCV64.savedGpr initial i) := by
  obtain ⟨u, selectTrace, plen, selectRun, selectCursor, selectBound, prefixReg, prefixEq, kept⟩ := select_prefix_read_grants entry cursor state family
  have us : u.regs.get? .x25 = some (stateBase p initial) := (kept .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans state
  have ue : u.regs.get? .x19 = some excluded := (kept .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans excludedReg
  have uc : u.regs.get? .x9 = some (candidateBase initial) := (kept .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans candidateReg
  have uw : u.regs.get? .x18 = some bucket := (kept .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans wanted
  obtain ⟨v, setupRun, setupCursor, slot, count, total, sub, prefixKept, setupKept⟩ := scan_setup_exact entry selectCursor us
  have vs : v.regs.get? .x25 = some (stateBase p initial) := (setupKept .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans us
  have ve : v.regs.get? .x19 = some excluded := (setupKept .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ue
  have vc : v.regs.get? .x9 = some (candidateBase initial) := (setupKept .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans uc
  have vw : v.regs.get? .x18 = some bucket := (setupKept .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans uw
  have bits : plen.toNat ≤ 128 := prefixEq ▸ entry.prefixFits
  obtain ⟨t, tail, exit, exitBound, frame, pc, value, sp, saved⟩ := scan_reference_exit_granted entry plen excluded bucket bits prefixEq setupCursor slot ve vc (prefixKept.trans prefixReg) vs vw count total sub
  exact ⟨t, _, selectRun.toReplay.append (setupRun.toReplay.append exit), (by
    intro event belongs
    simp only [List.mem_append, List.mem_map] at belongs
    rcases belongs with ⟨obs, present, rfl⟩ | ⟨obs, present, rfl⟩ | rest
    · exact input_read_granted_is_granted (selectBound obs present)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at present
      rcases present with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals constructor
      all_goals intro a w impossible <;> cases impossible
    · exact exitBound event rest), frame, pc, value, sp, saved⟩

theorem candidate_scan_exit_granted {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (excluded bucket : Address) (cursor : Cursor p initial base 37 s)
    (state : s.regs.get? .x25 = some (stateBase p initial))
    (excludedReg : s.regs.get? .x19 = some excluded)
    (candidateReg : s.regs.get? .x9 = some (candidateBase initial))
    (wanted : s.regs.get? .x18 = some bucket) :
    ∃ t trace, Replay base (returnPC initial) s trace t ∧ (∀ event ∈ trace, EventGranted p initial event) ∧ Frame p initial t ∧
      t.regs.get? .PC = some (returnPC initial) ∧
      t.regs.get? .x10 = some (if within (policy p initial) (referenceCounts p initial excluded bucket) then 1#64 else 0#64) ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr t i = Discv5.Bucket.RISCV64.savedGpr initial i) := by
  let value := mappedBytes (Discv5.Bucket.RISCV64.view p initial) (candidateBase initial + (8 : BitVec 12).signExtend 64) 8
  let u := advanceData s (sitePC base 38) .x5 value
  have first := read_candidate_family entry cursor candidateReg
  have eq : value = (candidate p initial).family := rfl
  have us : u.regs.get? .x25 = some (stateBase p initial) := written_read _ _ (by decide) (by decide) (by decide) state
  have ue : u.regs.get? .x19 = some excluded := written_read _ _ (by decide) (by decide) (by decide) excludedReg
  have uc : u.regs.get? .x9 = some (candidateBase initial) := written_read _ _ (by decide) (by decide) (by decide) candidateReg
  have uw : u.regs.get? .x18 = some bucket := written_read _ _ (by decide) (by decide) (by decide) wanted
  have uf : u.regs.get? .x5 = some (candidate p initial).family := by rw [← eq]; exact written_value _ _ (by decide)
  obtain ⟨t, tail, exit, exitBound, frame, pc, result, sp, saved⟩ := family_scan_exit_granted entry excluded bucket first.2 us uf ue uc uw
  exact ⟨t, _, first.1.toReplay.append exit, (by
    intro event belongs
    simp only [List.mem_append, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at belongs
    rcases belongs with rfl | rest
    · apply input_read_granted_is_granted
      simpa using (fixed_candidate_events entry).1
    · exact exitBound event rest), frame, pc, result, sp, saved⟩


theorem candidate_lan_run_read_grants {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 35 s)
    (candidate : s.regs.get? .x10 = some (candidateBase initial)) :
    ∃ final trace, Replay base (returnPC initial) s trace final ∧ Cursor p initial base 36 final ∧
      final.regs.get? .x10 = some (Discv5.IPLAN.reference
        (Discv5.IPLAN.RISCV64.family (view p (enterLAN s base)) (candidateBase initial))
        (Discv5.IPLAN.RISCV64.address (view p (enterLAN s base)) (candidateBase initial))) ∧
      (∀ event ∈ trace, EventInputReadGranted p initial event) ∧
      ∀ r, Discv5.IPLAN.RISCV64.writable r = false → r ≠ .x1 → final.regs.get? r = s.regs.get? r := by
  let u := enterLAN s base
  have call := invoke_candidate_lan entry cursor
  obtain ⟨final, childTrace, run, kept, memory, returned, result⟩ := candidate_lan_completed entry cursor candidate
  have resume : ∃ site ∈ sites, final.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset) := by
    exact ⟨siteAt 36, site_mem 36, returned⟩
  have replay : Replay base (returnPC initial) u (childTrace.map Event.lan) final := by
    simpa using (Replay.lan call.2.2.1 (lan_target_inside entry) run resume (Replay.done final))
  have frame : Frame p initial final := call.2.1.lanFrame kept memory
  have sp : final.regs.get? .x2 = some (stack initial).base :=
    (kept.registers .x2 rfl).trans call.2.2.2.2.1
  have spills : SpillsIntact p initial final := by
    intro j hj k hk
    rw [memory]
    exact call.2.2.2.2.2 j hj k hk
  have safety := candidate_lan_call_safety entry cursor candidate run
  refine ⟨final, _, call.1.toReplay.append replay, ⟨returned, frame, sp, spills⟩, result, ?_, ?_⟩
  · intro event belongs
    simp only [List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.mem_cons, List.mem_map] at belongs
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
    unfold enterLAN advanceData
    repeat first | rw [read_put_other _ _ _ _ notPC] | rw [read_put_other _ _ _ _ notNext] |
      rw [read_put_other _ _ _ _ notLink]



theorem candidate_LAN_exit_granted {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 35 s)
    (candidateReg : s.regs.get? .x10 = some (candidateBase initial))
    (isLAN : Discv5.IPLAN.reference (candidate p initial).family (candidate p initial).address ≠ 0#64) :
    ∃ final trace, Replay base (returnPC initial) s trace final ∧ (∀ event ∈ trace, EventGranted p initial event) ∧ Frame p initial final ∧
      final.regs.get? .PC = some (returnPC initial) ∧ final.regs.get? .x10 = some 1#64 ∧
      final.regs.get? .x2 = initial.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr final i = Discv5.Bucket.RISCV64.savedGpr initial i) := by
  obtain ⟨u, tr, run, atResult, result, bound, kept⟩ := candidate_lan_run_read_grants entry cursor candidateReg
  rw [candidate_lan_reference entry cursor] at result
  let value := Discv5.IPLAN.reference (candidate p initial).family (candidate p initial).address
  have gate := candidate_lan_result_gate entry atResult value result
  rw [if_neg isLAN] at gate
  obtain ⟨final, exit, frame, pc, value, sp, saved⟩ := disabled_exit_exact entry gate.2
  exact ⟨final, _, run.append (gate.1.toReplay.append exit.toReplay), (by
    intro event belongs
    simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at belongs
    rcases belongs with fromChild | rfl | rfl | fromExit
    · exact input_read_granted_is_granted (bound event fromChild)
    · constructor <;> intro a w impossible <;> cases impossible
    · constructor <;> intro a w impossible <;> cases impossible
    · exact exit_events_granted entry event fromExit), frame, pc, value, sp, saved⟩


theorem candidate_nonLAN_continue_read_grants {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 35 s)
    (candidateReg : s.regs.get? .x10 = some (candidateBase initial))
    (nonLAN : Discv5.IPLAN.reference (candidate p initial).family (candidate p initial).address = 0#64) :
    ∃ final trace, Replay base (returnPC initial) s trace final ∧ Cursor p initial base 37 final ∧ (∀ event ∈ trace, EventInputReadGranted p initial event) ∧
      ∀ r, Discv5.IPLAN.RISCV64.writable r = false → r ≠ .x1 → final.regs.get? r = s.regs.get? r := by
  obtain ⟨u, tr, run, atResult, result, bound, kept⟩ := candidate_lan_run_read_grants entry cursor candidateReg
  rw [candidate_lan_reference entry cursor, nonLAN] at result
  have gate := candidate_lan_result_gate entry atResult 0#64 result
  let t := advance u (sitePC base 37)
  refine ⟨t, _, run.append gate.1.toReplay, gate.2, ?_, ?_⟩
  · intro event belongs
    simp only [List.mem_append, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at belongs
    rcases belongs with fromChild | rfl
    · exact bound event fromChild
    · constructor
      · intro a w impossible; cases impossible
      · rfl
  · intro r hw h1
    have hpc : r ≠ .PC := by intro eq; subst r; cases hw
    have hn : r ≠ .nextPC := by intro eq; subst r; cases hw
    unfold t advance
    repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn]
    exact kept r hw h1


theorem lan_policy_exit_granted {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (excluded bucket : Address) (cursor : Cursor p initial base 29 s)
    (state : s.regs.get? .x25 = some (stateBase p initial))
    (excludedReg : s.regs.get? .x19 = some excluded)
    (candidateReg : s.regs.get? .x9 = some (candidateBase initial))
    (wanted : s.regs.get? .x18 = some bucket) :
    ∃ t trace, Replay base (returnPC initial) s trace t ∧ (∀ event ∈ trace, EventGranted p initial event) ∧ Frame p initial t ∧
      t.regs.get? .PC = some (returnPC initial) ∧
      t.regs.get? .x10 = some (if (!(policy p initial).limitLAN && (candidate p initial).isLAN) ||
        within (policy p initial) (referenceCounts p initial excluded bucket) then 1#64 else 0#64) ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr t i = Discv5.Bucket.RISCV64.savedGpr initial i) := by
  obtain ⟨u, run, atLoad, ptr, _, kept⟩ := policy_lan_address_exact entry cursor state
  let value := mappedBytes (view p initial) ((stateBase p initial + 0x828#64) + (0 : BitVec 12).signExtend 64) 8
  let v := advanceData u (sitePC base 33) .x5 value
  have load := read_policy_lan entry atLoad ptr
  have flag : (policy p initial).limitLAN = (value != 0#64) := by
    unfold value
    rw [show (stateBase p initial + 0x828#64) + (0 : BitVec 12).signExtend 64 = stateBase p initial + 0x828#64 from BitVec.add_zero _]
    rfl
  have keepV (r : Register) (hpc : r ≠ .PC) (hn : r ≠ .nextPC) (h17 : r ≠ .x17) (h5 : r ≠ .x5) : v.regs.get? r = s.regs.get? r := by
    unfold v advanceData
    repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h5]
    exact kept r hpc hn h17
  have gate := lan_policy_gate entry load.2 value (written_value _ _ (by decide))
  by_cases zero : value = 0#64
  · rw [if_pos zero] at gate
    let w := advance v (sitePC base 34)
    have keepW (r : Register) (hpc : r ≠ .PC) (hn : r ≠ .nextPC) (h17 : r ≠ .x17) (h5 : r ≠ .x5) : w.regs.get? r = s.regs.get? r := by
      unfold w advance
      repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn]
      exact keepV r hpc hn h17 h5
    have wc : w.regs.get? .x9 = some (candidateBase initial) := (keepW .x9 (by decide) (by decide) (by decide) (by decide)).trans candidateReg
    let x := advanceData w (sitePC base 35) .x10 (candidateBase initial)
    have arg := candidate_argument entry gate.2 wc
    have xc : x.regs.get? .x10 = some (candidateBase initial) := written_value _ _ (by decide)
    cases lan_result_cases (candidate p initial).family (candidate p initial).address with
    | inl nonLAN =>
      obtain ⟨y, trY, runY, curY, candidateBound, keepY⟩ := candidate_nonLAN_continue_read_grants entry arg.2 xc nonLAN
      have ys : y.regs.get? .x25 = some (stateBase p initial) := by
        rw [keepY .x25 (by decide) (by decide)]
        exact (written_read _ _ (by decide) (by decide) (by decide) ((keepW .x25 (by decide) (by decide) (by decide) (by decide)).trans state))
      have ye : y.regs.get? .x19 = some excluded := by
        rw [keepY .x19 (by decide) (by decide)]
        exact (written_read _ _ (by decide) (by decide) (by decide) ((keepW .x19 (by decide) (by decide) (by decide) (by decide)).trans excludedReg))
      have yc : y.regs.get? .x9 = some (candidateBase initial) := by
        rw [keepY .x9 (by decide) (by decide)]
        exact written_read _ _ (by decide) (by decide) (by decide) wc
      have yw : y.regs.get? .x18 = some bucket := by
        rw [keepY .x18 (by decide) (by decide)]
        exact (written_read _ _ (by decide) (by decide) (by decide) ((keepW .x18 (by decide) (by decide) (by decide) (by decide)).trans wanted))
      obtain ⟨t, tail, exit, scanBound, frame, pc, result, sp, saved⟩ := candidate_scan_exit_granted entry excluded bucket curY ys ye yc yw
      refine ⟨t, _, run.toReplay.append (load.1.toReplay.append (gate.1.toReplay.append (arg.1.toReplay.append (runY.append exit)))), ?_, frame, pc, ?_, sp, saved⟩
      · intro event belongs
        simp only [List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at belongs
        rcases belongs with pre | rfl | rfl | rfl | fromChild | fromExit
        · rcases pre with rfl | rfl | rfl <;> (constructor <;> intro a w impossible <;> cases impossible)
        all_goals first | exact input_read_granted_is_granted (by simpa [policyLoan, BitVec.add_assoc] using (fixed_policy_events entry).2.2.1) | exact input_read_granted_is_granted (candidateBound event fromChild) | exact scanBound event fromExit | exact exitBound event fromExit | (constructor <;> intro a w impossible <;> cases impossible)
      · simpa [flag, zero, Endpoint.isLAN, nonLAN] using result
    | inr yesLAN =>
      have notZero : Discv5.IPLAN.reference (candidate p initial).family (candidate p initial).address ≠ 0#64 := by rw [yesLAN]; decide
      obtain ⟨t, tail, exit, exitBound, frame, pc, result, sp, saved⟩ := candidate_LAN_exit_granted entry arg.2 xc notZero
      refine ⟨t, _, run.toReplay.append (load.1.toReplay.append (gate.1.toReplay.append (arg.1.toReplay.append exit))), ?_, frame, pc, ?_, sp, saved⟩
      · intro event belongs
        simp only [List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at belongs
        rcases belongs with pre | rfl | rfl | rfl | fromExit
        · rcases pre with rfl | rfl | rfl <;> (constructor <;> intro a w impossible <;> cases impossible)
        all_goals first | exact input_read_granted_is_granted (by simpa [policyLoan, BitVec.add_assoc] using (fixed_policy_events entry).2.2.1) | exact input_read_granted_is_granted (candidateBound event fromChild) | exact scanBound event fromExit | exact exitBound event fromExit | (constructor <;> intro a w impossible <;> cases impossible)
      · simpa [flag, zero, Endpoint.isLAN, yesLAN] using result
  · rw [if_neg zero] at gate
    let w := advance v (sitePC base 37)
    have keepW (r : Register) (hpc : r ≠ .PC) (hn : r ≠ .nextPC) (h17 : r ≠ .x17) (h5 : r ≠ .x5) : w.regs.get? r = s.regs.get? r := by
      unfold w advance
      repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn]
      exact keepV r hpc hn h17 h5
    have ws : w.regs.get? .x25 = some (stateBase p initial) := (keepW .x25 (by decide) (by decide) (by decide) (by decide)).trans state
    have we : w.regs.get? .x19 = some excluded := (keepW .x19 (by decide) (by decide) (by decide) (by decide)).trans excludedReg
    have wc : w.regs.get? .x9 = some (candidateBase initial) := (keepW .x9 (by decide) (by decide) (by decide) (by decide)).trans candidateReg
    have ww : w.regs.get? .x18 = some bucket := (keepW .x18 (by decide) (by decide) (by decide) (by decide)).trans wanted
    obtain ⟨t, tail, exit, scanBound, frame, pc, result, sp, saved⟩ := candidate_scan_exit_granted entry excluded bucket gate.2 ws we wc ww
    refine ⟨t, _, run.toReplay.append (load.1.toReplay.append (gate.1.toReplay.append exit)), ?_, frame, pc, ?_, sp, saved⟩
    · intro event belongs
      simp only [List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at belongs
      rcases belongs with pre | rfl | rfl | fromExit
      · rcases pre with rfl | rfl | rfl <;> (constructor <;> intro a w impossible <;> cases impossible)
      all_goals first | exact input_read_granted_is_granted (by simpa [policyLoan, BitVec.add_assoc] using (fixed_policy_events entry).2.2.1) | exact scanBound event fromExit | (constructor <;> intro a w impossible <;> cases impossible)
    · simpa [flag, zero] using result


theorem disabled_policy_path_granted {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 19 s)
    (state : s.regs.get? .x25 = some (stateBase p initial))
    (limitsZero :
      mappedBytes (view p initial) ((policyLoan p initial).base + (0 : BitVec 12).signExtend 64) 8 |||
      mappedBytes (view p initial) ((stateBase p initial + 0x810#64) + (0 : BitVec 12).signExtend 64) 8 = 0#64) :
    ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧ (∀ event ∈ trace.map Event.caller, EventGranted p initial event) ∧ Frame p initial t ∧
      t.regs.get? .PC = some (returnPC initial) ∧ t.regs.get? .x10 = some 1#64 ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr t i = Discv5.Bucket.RISCV64.savedGpr initial i) := by
  let a := mappedBytes (view p initial) ((policyLoan p initial).base + (0 : BitVec 12).signExtend 64) 8
  let b := mappedBytes (view p initial) ((stateBase p initial + 0x810#64) + (0 : BitVec 12).signExtend 64) 8
  obtain ⟨u, runU, curU, ptrU, stateU, _⟩ := policy_address_exact entry cursor state
  let v := advanceData u (sitePC base 23) .x5 a
  have stepV : BodyReplay base (returnPC initial) u [callerEvent base 22 ((policyLoan p initial).base + (0 : BitVec 12).signExtend 64)] v ∧ Cursor p initial base 23 v :=
    read_policy_first entry curU ptrU
  have stateV : v.regs.get? .x25 = some (stateBase p initial) :=
    written_read _ _ (by decide) (by decide) (by decide) stateU
  have firstV : v.regs.get? .x5 = some a := written_value _ _ (by decide)
  obtain ⟨w, runW, curW, ptrW, firstW, _⟩ := policy_second_address_exact entry stepV.2 stateV
  let x := advanceData w (sitePC base 27) .x6 b
  have stepX : BodyReplay base (returnPC initial) w [callerEvent base 26 ((stateBase p initial + 0x810#64) + (0 : BitVec 12).signExtend 64)] x ∧ Cursor p initial base 27 x :=
    read_policy_second entry curW ptrW
  have firstX : x.regs.get? .x5 = some a :=
    written_read _ _ (by decide) (by decide) (by decide) (firstW.trans firstV)
  have secondX : x.regs.get? .x6 = some b := written_value _ _ (by decide)
  let y := advanceData x (sitePC base 28) .x5 (a ||| b)
  have stepY := combine_limits entry stepX.2 a b firstX secondX
  have combined : y.regs.get? .x5 = some (a ||| b) := written_value _ _ (by decide)
  have gate := policy_gate entry stepY.2 (a ||| b) combined
  have zero : a ||| b = 0#64 := limitsZero
  simp only [zero, if_true] at gate
  rw [zero] at stepY
  obtain ⟨t, runZ, frame, pc, result, sp, saved⟩ := disabled_exit_exact entry gate.2
  exact ⟨t, _, runU.append (stepV.1.append (runW.append (stepX.1.append (stepY.1.append (gate.1.append runZ))))),
    (by
      intro event belongs
      simp only [List.cons_append, List.nil_append, List.map_cons, List.mem_cons] at belongs
      rcases belongs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | fromExit
      all_goals first | exact input_read_granted_is_granted (by simpa [policyLoan, BitVec.add_assoc] using (fixed_policy_events entry).1) | exact input_read_granted_is_granted (by simpa [policyLoan, BitVec.add_assoc] using (fixed_policy_events entry).2.1) | exact exit_events_granted entry event fromExit | (constructor <;> intro a w impossible <;> cases impossible)), frame, pc, result, sp, saved⟩


theorem policy_path_exit_granted {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (excluded bucket : Address) (cursor : Cursor p initial base 19 s)
    (state : s.regs.get? .x25 = some (stateBase p initial))
    (excludedReg : s.regs.get? .x19 = some excluded)
    (candidateReg : s.regs.get? .x9 = some (candidateBase initial))
    (wanted : s.regs.get? .x18 = some bucket) :
    ∃ t trace, Replay base (returnPC initial) s trace t ∧ (∀ event ∈ trace, EventGranted p initial event) ∧ Frame p initial t ∧
      t.regs.get? .PC = some (returnPC initial) ∧
      t.regs.get? .x10 = some (if (policy p initial).bypass (candidate p initial) ||
        within (policy p initial) (referenceCounts p initial excluded bucket) then 1#64 else 0#64) ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr t i = Discv5.Bucket.RISCV64.savedGpr initial i) := by
  let a := mappedBytes (view p initial) ((policyLoan p initial).base + (0 : BitVec 12).signExtend 64) 8
  let b := mappedBytes (view p initial) ((stateBase p initial + 0x810#64) + (0 : BitVec 12).signExtend 64) 8
  have aa : a = (policy p initial).bucketLimit := by
    unfold a
    rw [show (policyLoan p initial).base + (0 : BitVec 12).signExtend 64 = (policyLoan p initial).base from BitVec.add_zero _]
    rfl
  have bb : b = (policy p initial).tableLimit := by
    unfold b
    rw [show (stateBase p initial + 0x810#64) + (0 : BitVec 12).signExtend 64 = stateBase p initial + 0x810#64 from BitVec.add_zero _]
    rfl
  by_cases zero : a ||| b = 0#64
  · obtain ⟨t, trace, run, bound, frame, pc, result, sp, saved⟩ := disabled_policy_path_granted entry cursor state zero
    have both := (limits_or_zero a b).mp zero
    rw [aa] at both
    rw [bb] at both
    refine ⟨t, _, run.toReplay, bound, frame, pc, ?_, sp, saved⟩
    simpa [Policy.bypass, both.1, both.2] using result
  · obtain ⟨u, runU, curU, ptrU, stateU, keptU⟩ := policy_address_exact entry cursor state
    let v := advanceData u (sitePC base 23) .x5 a
    have stepV := read_policy_first entry curU ptrU
    have stateV : v.regs.get? .x25 = some (stateBase p initial) := written_read _ _ (by decide) (by decide) (by decide) stateU
    obtain ⟨w, runW, curW, ptrW, firstW, keptW⟩ := policy_second_address_exact entry stepV.2 stateV
    let x := advanceData w (sitePC base 27) .x6 b
    have stepX := read_policy_second entry curW ptrW
    have firstX : x.regs.get? .x5 = some a := written_read _ _ (by decide) (by decide) (by decide) (firstW.trans (written_value _ _ (by decide)))
    let y := advanceData x (sitePC base 28) .x5 (a ||| b)
    have stepY := combine_limits entry stepX.2 a b firstX (written_value _ _ (by decide))
    have gate := policy_gate entry stepY.2 (a ||| b) (written_value _ _ (by decide))
    rw [if_neg zero] at gate
    let z := advance y (sitePC base 29)
    have preserved (r : Register) (hpc : r ≠ .PC) (hn : r ≠ .nextPC) (h17 : r ≠ .x17) (h5 : r ≠ .x5) (h6 : r ≠ .x6) : z.regs.get? r = s.regs.get? r := by
      unfold z y x advance advanceData
      repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h5] | rw [read_put_other _ _ _ _ h6]
      rw [keptW r hpc hn h17]
      unfold advanceData
      repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h5]
      exact keptU r hpc hn h17
    have zs : z.regs.get? .x25 = some (stateBase p initial) := (preserved .x25 (by decide) (by decide) (by decide) (by decide) (by decide)).trans state
    have ze : z.regs.get? .x19 = some excluded := (preserved .x19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans excludedReg
    have zc : z.regs.get? .x9 = some (candidateBase initial) := (preserved .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans candidateReg
    have zw : z.regs.get? .x18 = some bucket := (preserved .x18 (by decide) (by decide) (by decide) (by decide) (by decide)).trans wanted
    obtain ⟨t, trace, rest, bound, frame, pc, result, sp, saved⟩ := lan_policy_exit_granted entry excluded bucket gate.2 zs ze zc zw
    refine ⟨t, _, runU.toReplay.append (stepV.1.toReplay.append (runW.toReplay.append (stepX.1.toReplay.append (stepY.1.toReplay.append (gate.1.toReplay.append rest))))), (by
      intro event belongs
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons] at belongs
      rcases belongs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | fromRest
      all_goals first | exact input_read_granted_is_granted (by simpa [policyLoan, BitVec.add_assoc] using (fixed_policy_events entry).1) | exact input_read_granted_is_granted (by simpa [policyLoan, BitVec.add_assoc] using (fixed_policy_events entry).2.1) | exact bound event fromRest | (constructor <;> intro a w impossible <;> cases impossible)), frame, pc, ?_, sp, saved⟩
    have notBoth : ¬ ((policy p initial).bucketLimit = 0#64 ∧ (policy p initial).tableLimit = 0#64) := by
      intro h
      apply zero
      apply (limits_or_zero a b).mpr
      exact ⟨aa.trans h.1, bb.trans h.2⟩
    by_cases htable : (policy p initial).tableLimit = 0#64
    · have hbucket : (policy p initial).bucketLimit ≠ 0#64 := by intro h; exact notBoth ⟨h, htable⟩
      simpa [Policy.bypass, htable, hbucket] using result
    · simpa [Policy.bypass, htable] using result


theorem function_run_granted {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ t trace, Replay base (returnPC s) s trace t ∧ (∀ event ∈ trace, EventGranted p s event) ∧ Frame p s t ∧
      t.regs.get? .PC = some (returnPC s) ∧ t.regs.get? .x10 = some (result p s) ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr t i = Discv5.Bucket.RISCV64.savedGpr s i) := by
  obtain ⟨u, run, cursor, context, candidate, wanted, excluded⟩ := save_arguments_exact entry
  let v := advanceData u (sitePC base 19) .x25 (stateBase p s)
  have load := read_context entry cursor context
  have stateV : v.regs.get? .x25 = some (stateBase p s) := written_value _ _ (by decide)
  have candidateV : v.regs.get? .x9 = some (candidateBase s) := written_read _ _ (by decide) (by decide) (by decide) (candidate.trans entry.candidateReg)
  have wantedV : v.regs.get? .x18 = some ((s.regs.get? .x12).getD 0) := written_read _ _ (by decide) (by decide) (by decide) (wanted.trans entry.bucketReg)
  have excludedV : v.regs.get? .x19 = some ((s.regs.get? .x13).getD 0) := written_read _ _ (by decide) (by decide) (by decide) (excluded.trans entry.excludeReg)
  obtain ⟨t, tail, rest, bound, frame, pc, value, sp, saved⟩ := policy_path_exit_granted entry _ _ load.2 stateV excludedV candidateV wantedV
  refine ⟨t, _, (entry_path entry).toReplay.append (run.toReplay.append (load.1.toReplay.append rest)), ?_, frame, pc, ?_, sp, saved⟩
  · intro event belongs
    simp only [List.mem_append, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at belongs
    rcases belongs with first | pre | rfl | fromRest
    · exact entry_events_granted entry event first
    · rcases pre with rfl | rfl | rfl | rfl <;> (constructor <;> intro a w impossible <;> cases impossible)
    all_goals first | exact input_read_granted_is_granted (context_event entry) | exact bound event fromRest | (constructor <;> intro a w impossible <;> cases impossible)
  · exact value

theorem replay_events_granted {p : Placement} {s u : Machine} {base : Address} {seen : List Event}
    (entry : Entry p s base) (steps : Replay base (returnPC s) s seen u) :
    ∀ event ∈ seen, EventGranted p s event := by
  obtain ⟨t, trace, run, safe, frame, returned, value, sp, saved⟩ := function_run_granted entry
  exact completed_trace_property_transfers entry run returned steps (EventGranted p s) safe

end Discv5.IPFits.RISCV64
