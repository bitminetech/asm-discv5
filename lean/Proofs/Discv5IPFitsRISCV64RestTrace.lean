import Proofs.Discv5IPFitsRISCV64RoundTrace

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
namespace Discv5.IPFits.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

theorem table_limit_address_exact {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 81 s)
    (state : s.regs.get? .x25 = some (stateBase p initial)) :
    ∃ t, BodyReplay base (returnPC initial) s [callerEvent base 81, callerEvent base 82, callerEvent base 83] t ∧ Cursor p initial base 84 t ∧
      t.regs.get? .x17 = some (stateBase p initial + 0x810#64) ∧
      t.regs.get? .x5 = s.regs.get? .x5 ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x17 → t.regs.get? r = s.regs.get? r := by
  let u := advanceData s (sitePC base 82) .x17 4096#64
  have one : BodyReplay base (returnPC initial) s [callerEvent base 81] u ∧ Cursor p initial base 82 u :=
    cursor.written (j := 82) entry .x17 4096#64 rfl (by decide) (by decide) rfl 0 rfl (by rfl)
  let v := advanceData u (sitePC base 83) .x17 0x810#64
  have two : BodyReplay base (returnPC initial) u [callerEvent base 82] v ∧ Cursor p initial base 83 v :=
    one.2.written (j := 83) entry .x17 0x810#64 rfl (by decide) (by decide) rfl 0 rfl (by
      let ready := put u .nextPC (sitePC base 83)
      have known : ready.regs.get? .x17 = some 4096#64 :=
        prepared_read _ (by decide) (written_value _ _ (by decide))
      have rd : (rX_bits (.Regidx 17)).run ready = .ok 4096#64 ready := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x17 _ known]
      have calculation : 4096#64 + ((-2032 : BitVec 12).signExtend 64) = 0x810#64 := by bv_decide
      rw [← calculation]
      exact add_immediate (-2032) (.Regidx 17) (.Regidx 17) 4096#64 rd rfl)
  let w := advanceData v (sitePC base 84) .x17 (stateBase p initial + 0x810#64)
  have three : BodyReplay base (returnPC initial) v [callerEvent base 83] w ∧ Cursor p initial base 84 w :=
    two.2.written (j := 84) entry .x17 (stateBase p initial + 0x810#64) rfl (by decide) (by decide) rfl 0 rfl (by
      let ready := put v .nextPC (sitePC base 84)
      have hs : ready.regs.get? .x25 = some (stateBase p initial) := by
        unfold ready v u advanceData
        repeat rw [read_put_other _ _ _ _ (by decide)]
        exact state
      have ho : ready.regs.get? .x17 = some 0x810#64 :=
        prepared_read _ (by decide) (written_value _ _ (by decide))
      have rs : (rX_bits (.Regidx 25)).run ready = .ok (stateBase p initial) ready := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x25 _ hs]
      have ro : (rX_bits (.Regidx 17)).run ready = .ok 0x810#64 ready := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x17 _ ho]
      change (execute_RTYPE (.Regidx 25) (.Regidx 17) (.Regidx 17) .ADD).run ready = _
      simp only [execute_RTYPE, run_bind, run_pure, rs, ro]
      rw [BitVec.add_comm (0x810#64) (stateBase p initial)]
      rfl)
  refine ⟨w, one.1.append (two.1.append three.1), three.2, written_value _ _ (by decide), ?_, ?_⟩
  · unfold w v u advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
  · intro r hpc hn h17
    unfold w v u advanceData
    repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h17]

theorem bucket_limit_address_exact {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 87 s)
    (state : s.regs.get? .x25 = some (stateBase p initial)) :
    ∃ t, BodyReplay base (returnPC initial) s [callerEvent base 87, callerEvent base 88, callerEvent base 89] t ∧ Cursor p initial base 90 t ∧
      t.regs.get? .x17 = some (stateBase p initial + 0x808#64) ∧
      t.regs.get? .x5 = s.regs.get? .x5 ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x17 → t.regs.get? r = s.regs.get? r := by
  let u := advanceData s (sitePC base 88) .x17 4096#64
  have one : BodyReplay base (returnPC initial) s [callerEvent base 87] u ∧ Cursor p initial base 88 u :=
    cursor.written (j := 88) entry .x17 4096#64 rfl (by decide) (by decide) rfl 0 rfl (by rfl)
  let v := advanceData u (sitePC base 89) .x17 0x808#64
  have two : BodyReplay base (returnPC initial) u [callerEvent base 88] v ∧ Cursor p initial base 89 v :=
    one.2.written (j := 89) entry .x17 0x808#64 rfl (by decide) (by decide) rfl 0 rfl (by
      let ready := put u .nextPC (sitePC base 89)
      have known : ready.regs.get? .x17 = some 4096#64 :=
        prepared_read _ (by decide) (written_value _ _ (by decide))
      have rd : (rX_bits (.Regidx 17)).run ready = .ok 4096#64 ready := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x17 _ known]
      have calculation : 4096#64 + ((-2040 : BitVec 12).signExtend 64) = 0x808#64 := by bv_decide
      rw [← calculation]
      exact add_immediate (-2040) (.Regidx 17) (.Regidx 17) 4096#64 rd rfl)
  let w := advanceData v (sitePC base 90) .x17 (stateBase p initial + 0x808#64)
  have three : BodyReplay base (returnPC initial) v [callerEvent base 89] w ∧ Cursor p initial base 90 w :=
    two.2.written (j := 90) entry .x17 (stateBase p initial + 0x808#64) rfl (by decide) (by decide) rfl 0 rfl (by
      let ready := put v .nextPC (sitePC base 90)
      have hs : ready.regs.get? .x25 = some (stateBase p initial) := by
        unfold ready v u advanceData
        repeat rw [read_put_other _ _ _ _ (by decide)]
        exact state
      have ho : ready.regs.get? .x17 = some 0x808#64 :=
        prepared_read _ (by decide) (written_value _ _ (by decide))
      have rs : (rX_bits (.Regidx 25)).run ready = .ok (stateBase p initial) ready := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x25 _ hs]
      have ro : (rX_bits (.Regidx 17)).run ready = .ok 0x808#64 ready := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x17 _ ho]
      change (execute_RTYPE (.Regidx 25) (.Regidx 17) (.Regidx 17) .ADD).run ready = _
      simp only [execute_RTYPE, run_bind, run_pure, rs, ro]
      rw [BitVec.add_comm (0x808#64) (stateBase p initial)]
      rfl)
  refine ⟨w, one.1.append (two.1.append three.1), three.2, written_value _ _ (by decide), ?_, ?_⟩
  · unfold w v u advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
  · intro r hpc hn h17
    unfold w v u advanceData
    repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h17]

theorem table_limit_path_bounded {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 81 s)
    (state : s.regs.get? .x25 = some (stateBase p initial)) (count : Address)
    (countReg : s.regs.get? .x22 = some count) :
    let limit := mappedBytes (view p initial) ((stateBase p initial + 0x810#64) + (0 : BitVec 12).signExtend 64) 8
    let next : Index := if limit = 0#64 then 87 else if limit.toNat ≤ count.toNat then 94 else 87
    ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧ Cursor p initial base next t ∧ trace.length ≤ 6 ∧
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
    Cursor p initial base (if limit = 0#64 then 87 else if limit.toNat ≤ count.toNat then 94 else 87) t ∧ trace.length ≤ 6 ∧
    ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x17 → r ≠ .x5 → t.regs.get? r = s.regs.get? r
  by_cases zero : limit = 0#64
  · rw [if_pos zero] at gate
    let t := advance v (sitePC base 87)
    refine ⟨t, _, run.append (load.1.append gate.1), ?_, ?_, ?_⟩
    · simpa only [if_pos zero] using gate.2
    · simp only [List.length_append, List.length_cons, List.length_nil]; decide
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
    · simp only [List.length_append, List.length_cons, List.length_nil]; decide
    · intro r hpc hn h17 h5
      unfold t advance
      repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn]
      exact keepW r hpc hn h17 h5


theorem bucket_limit_path_bounded {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 87 s)
    (state : s.regs.get? .x25 = some (stateBase p initial)) (count : Address)
    (countReg : s.regs.get? .x23 = some count) :
    let limit := mappedBytes (view p initial) (((policyLoan p initial).base) + (0 : BitVec 12).signExtend 64) 8
    let next : Index := if limit = 0#64 then 93 else if limit.toNat ≤ count.toNat then 94 else 93
    ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧ Cursor p initial base next t ∧ trace.length ≤ 6 ∧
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
    Cursor p initial base (if limit = 0#64 then 93 else if limit.toNat ≤ count.toNat then 94 else 93) t ∧ trace.length ≤ 6 ∧
    ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x17 → r ≠ .x5 → t.regs.get? r = s.regs.get? r
  by_cases zero : limit = 0#64
  · rw [if_pos zero] at gate
    let t := advance v (sitePC base 93)
    refine ⟨t, _, run.append (load.1.append gate.1), ?_, ?_, ?_⟩
    · simpa only [if_pos zero] using gate.2
    · simp only [List.length_append, List.length_cons, List.length_nil]; decide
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
    · simp only [List.length_append, List.length_cons, List.length_nil]; decide
    · intro r hpc hn h17 h5
      unfold t advance
      repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn]
      exact keepW r hpc hn h17 h5


theorem rejected_exit_exact {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 94 s)
    (result : s.regs.get? .x10 = some 0#64) :
    ∃ t, BodyReplay base (returnPC initial) s (exitTrace initial base) t ∧ Frame p initial t ∧
      t.regs.get? .PC = some (returnPC initial) ∧ t.regs.get? .x10 = some 0#64 ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr t i = Discv5.Bucket.RISCV64.savedGpr initial i) := by
  have pc : s.regs.get? .PC = some (base + 280#64) := cursor.pc
  obtain ⟨t, run, frame, pc', value, sp, saved⟩ := exit_fits entry cursor.frame pc cursor.stackReg cursor.spills
  exact ⟨t, run, frame, pc', value.trans result, sp, saved⟩

theorem disabled_exit_exact {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 93 s) :
    ∃ t, BodyReplay base (returnPC initial) s ([callerEvent base 93] ++ exitTrace initial base) t ∧ Frame p initial t ∧
      t.regs.get? .PC = some (returnPC initial) ∧ t.regs.get? .x10 = some 1#64 ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr t i = Discv5.Bucket.RISCV64.savedGpr initial i) := by
  let u := advanceData s (sitePC base 94) .x10 1#64
  have first : BodyReplay base (returnPC initial) s [callerEvent base 93] u ∧ Cursor p initial base 94 u :=
    cursor.written (j := 94) entry .x10 1#64 rfl (by decide) (by decide) rfl 0 rfl (by rfl)
  have pc : u.regs.get? .PC = some (base + 280#64) := first.2.pc
  obtain ⟨t, rest, frame, pc', result, sp, saved⟩ := exit_fits entry first.2.frame pc first.2.stackReg first.2.spills
  refine ⟨t, first.1.append rest, frame, pc', ?_, sp, saved⟩
  exact result.trans (written_value _ _ (by decide))

theorem limits_exit_bounded {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 80 s)
    (state : s.regs.get? .x25 = some (stateBase p initial)) (count bucketCount : Address)
    (countReg : s.regs.get? .x22 = some count) (bucketReg : s.regs.get? .x23 = some bucketCount) :
    ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧ trace.length ≤ 29 ∧ Frame p initial t ∧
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
  obtain ⟨v, tableTrace, tableRun, tableCursor, tableBound, tableKept⟩ := table_limit_path_bounded entry first.2 hs count hc
  rw [show (stateBase p initial + 0x810#64) + (0 : BitVec 12).signExtend 64 = stateBase p initial + 0x810#64 from BitVec.add_zero _] at tableCursor
  change Cursor p initial base (if table = 0#64 then 87 else if table.toNat ≤ count.toNat then 94 else 87) v at tableCursor
  rw [limit_next] at tableCursor
  have vr : v.regs.get? .x10 = some 0#64 := (tableKept .x10 (by decide) (by decide) (by decide) (by decide)).trans hr
  by_cases okTable : acceptsLimit table count = true
  · rw [okTable] at tableCursor
    have vs : v.regs.get? .x25 = some (stateBase p initial) := (tableKept .x25 (by decide) (by decide) (by decide) (by decide)).trans hs
    have vb : v.regs.get? .x23 = some bucketCount := (tableKept .x23 (by decide) (by decide) (by decide) (by decide)).trans hb
    obtain ⟨w, bucketTrace, bucketRun, bucketCursor, bucketBound, bucketKept⟩ := bucket_limit_path_bounded entry tableCursor vs bucketCount vb
    rw [show (policyLoan p initial).base + (0 : BitVec 12).signExtend 64 = (policyLoan p initial).base from BitVec.add_zero _] at bucketCursor
    change Cursor p initial base (if bucket = 0#64 then 93 else if bucket.toNat ≤ bucketCount.toNat then 94 else 93) w at bucketCursor
    rw [bucket_next] at bucketCursor
    have wr : w.regs.get? .x10 = some 0#64 := (bucketKept .x10 (by decide) (by decide) (by decide) (by decide)).trans vr
    by_cases okBucket : acceptsLimit bucket bucketCount = true
    · rw [okBucket] at bucketCursor
      obtain ⟨t, exit, frame, pc, value, sp, saved⟩ := disabled_exit_exact entry bucketCursor
      refine ⟨t, _, first.1.append (tableRun.append (bucketRun.append exit)), ?_, frame, pc, ?_, sp, saved⟩
      · simp only [List.length_append, List.length_cons, List.length_nil, exit_trace_length]; omega
      · change t.regs.get? .x10 = some (if acceptsLimit table count && acceptsLimit bucket bucketCount then 1#64 else 0#64)
        simpa only [okTable, okBucket, Bool.true_and, if_true] using value
    · have bad : acceptsLimit bucket bucketCount = false := by cases h : acceptsLimit bucket bucketCount with
        | false => rfl
        | true => exact False.elim (okBucket h)
      rw [bad] at bucketCursor
      obtain ⟨t, exit, frame, pc, value, sp, saved⟩ := rejected_exit_exact entry bucketCursor wr
      refine ⟨t, _, first.1.append (tableRun.append (bucketRun.append exit)), ?_, frame, pc, ?_, sp, saved⟩
      · simp only [List.length_append, List.length_cons, List.length_nil, exit_trace_length]; omega
      · change t.regs.get? .x10 = some (if acceptsLimit table count && acceptsLimit bucket bucketCount then 1#64 else 0#64)
        simpa only [okTable, bad, Bool.true_and, Bool.false_eq_true, if_false] using value
  · have bad : acceptsLimit table count = false := by cases h : acceptsLimit table count with
      | false => rfl
      | true => exact False.elim (okTable h)
    rw [bad] at tableCursor
    obtain ⟨t, exit, frame, pc, value, sp, saved⟩ := rejected_exit_exact entry tableCursor vr
    refine ⟨t, _, first.1.append (tableRun.append exit), ?_, frame, pc, ?_, sp, saved⟩
    · simp only [List.length_append, List.length_cons, List.length_nil, exit_trace_length]; omega
    · change t.regs.get? .x10 = some (if acceptsLimit table count && acceptsLimit bucket bucketCount then 1#64 else 0#64)
      simpa only [bad, Bool.false_and, Bool.false_eq_true, if_false] using value


theorem scan_reference_exit_bounded {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (plen excluded bucket : Address) (bits : plen.toNat ≤ 128)
    (hprefix : (policy p initial).prefix (candidate p initial) = plen.toNat)
    (cursor : Cursor p initial base 54 s)
    (slotReg : s.regs.get? .x20 = some (tableBase p initial)) (excludedReg : s.regs.get? .x19 = some excluded)
    (candidateReg : s.regs.get? .x9 = some (candidateBase initial)) (prefixReg : s.regs.get? .x24 = some plen)
    (state : s.regs.get? .x25 = some (stateBase p initial)) (wanted : s.regs.get? .x18 = some bucket)
    (countReg : s.regs.get? .x21 = some 442#64) (totalReg : s.regs.get? .x22 = some 0#64)
    (bucketReg : s.regs.get? .x23 = some 0#64) :
    ∃ t trace, Replay base (returnPC initial) s trace t ∧ trace.length ≤ 95059 ∧ Frame p initial t ∧
      t.regs.get? .PC = some (returnPC initial) ∧
      t.regs.get? .x10 = some (if within (policy p initial) (referenceCounts p initial excluded bucket) then 1#64 else 0#64) ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr t i = Discv5.Bucket.RISCV64.savedGpr initial i) := by
  obtain ⟨u, scanTrace, scanRun, scanBound, scanCursor, total, sub, kept⟩ :=
    scan_reference_loop_bounded entry plen excluded bucket bits hprefix cursor slotReg excludedReg candidateReg prefixReg state wanted countReg totalReg bucketReg
  have us : u.regs.get? .x25 = some (stateBase p initial) := (kept .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans state
  obtain ⟨t, exitTrace, exitRun, exitBound, frame, pc, value, sp, saved⟩ := limits_exit_bounded entry scanCursor us _ _ total sub
  refine ⟨t, _, scanRun.append exitRun.toReplay, (by simp only [List.length_append, List.length_map]; omega), frame, pc, ?_, sp, saved⟩
  simpa only [limits_reference] using value

theorem policy_prefix4_address_exact {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 38 s)
    (state : s.regs.get? .x25 = some (stateBase p initial)) :
    ∃ t, BodyReplay base (returnPC initial) s [callerEvent base 38, callerEvent base 39, callerEvent base 40] t ∧ Cursor p initial base 41 t ∧
      t.regs.get? .x17 = some (stateBase p initial + 0x818#64) ∧
      t.regs.get? .x5 = s.regs.get? .x5 ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x17 → t.regs.get? r = s.regs.get? r := by
  let u := advanceData s (sitePC base 39) .x17 4096#64
  have one : BodyReplay base (returnPC initial) s [callerEvent base 38] u ∧ Cursor p initial base 39 u :=
    cursor.written (j := 39) entry .x17 4096#64 rfl (by decide) (by decide) rfl 0 rfl (by rfl)
  let v := advanceData u (sitePC base 40) .x17 0x818#64
  have two : BodyReplay base (returnPC initial) u [callerEvent base 39] v ∧ Cursor p initial base 40 v :=
    one.2.written (j := 40) entry .x17 0x818#64 rfl (by decide) (by decide) rfl 0 rfl (by
      let ready := put u .nextPC (sitePC base 40)
      have known : ready.regs.get? .x17 = some 4096#64 :=
        prepared_read _ (by decide) (written_value _ _ (by decide))
      have rd : (rX_bits (.Regidx 17)).run ready = .ok 4096#64 ready := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x17 _ known]
      have calculation : 4096#64 + ((-2024 : BitVec 12).signExtend 64) = 0x818#64 := by bv_decide
      rw [← calculation]
      exact add_immediate (-2024) (.Regidx 17) (.Regidx 17) 4096#64 rd rfl)
  let w := advanceData v (sitePC base 41) .x17 (stateBase p initial + 0x818#64)
  have three : BodyReplay base (returnPC initial) v [callerEvent base 40] w ∧ Cursor p initial base 41 w :=
    two.2.written (j := 41) entry .x17 (stateBase p initial + 0x818#64) rfl (by decide) (by decide) rfl 0 rfl (by
      let ready := put v .nextPC (sitePC base 41)
      have hs : ready.regs.get? .x25 = some (stateBase p initial) := by
        unfold ready v u advanceData
        repeat rw [read_put_other _ _ _ _ (by decide)]
        exact state
      have ho : ready.regs.get? .x17 = some 0x818#64 :=
        prepared_read _ (by decide) (written_value _ _ (by decide))
      have rs : (rX_bits (.Regidx 25)).run ready = .ok (stateBase p initial) ready := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x25 _ hs]
      have ro : (rX_bits (.Regidx 17)).run ready = .ok 0x818#64 ready := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x17 _ ho]
      change (execute_RTYPE (.Regidx 25) (.Regidx 17) (.Regidx 17) .ADD).run ready = _
      simp only [execute_RTYPE, run_bind, run_pure, rs, ro]
      rw [BitVec.add_comm (0x818#64) (stateBase p initial)]
      rfl)
  refine ⟨w, one.1.append (two.1.append three.1), three.2, written_value _ _ (by decide), ?_, ?_⟩
  · unfold w v u advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
  · intro r hpc hn h17
    unfold w v u advanceData
    repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h17]


theorem policy_prefix6_address_exact {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 44 s)
    (state : s.regs.get? .x25 = some (stateBase p initial)) :
    ∃ t, BodyReplay base (returnPC initial) s [callerEvent base 44, callerEvent base 45, callerEvent base 46] t ∧ Cursor p initial base 47 t ∧
      t.regs.get? .x17 = some (stateBase p initial + 0x820#64) ∧
      t.regs.get? .x5 = s.regs.get? .x5 ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x17 → t.regs.get? r = s.regs.get? r := by
  let u := advanceData s (sitePC base 45) .x17 4096#64
  have one : BodyReplay base (returnPC initial) s [callerEvent base 44] u ∧ Cursor p initial base 45 u :=
    cursor.written (j := 45) entry .x17 4096#64 rfl (by decide) (by decide) rfl 0 rfl (by rfl)
  let v := advanceData u (sitePC base 46) .x17 0x820#64
  have two : BodyReplay base (returnPC initial) u [callerEvent base 45] v ∧ Cursor p initial base 46 v :=
    one.2.written (j := 46) entry .x17 0x820#64 rfl (by decide) (by decide) rfl 0 rfl (by
      let ready := put u .nextPC (sitePC base 46)
      have known : ready.regs.get? .x17 = some 4096#64 :=
        prepared_read _ (by decide) (written_value _ _ (by decide))
      have rd : (rX_bits (.Regidx 17)).run ready = .ok 4096#64 ready := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x17 _ known]
      have calculation : 4096#64 + ((-2016 : BitVec 12).signExtend 64) = 0x820#64 := by bv_decide
      rw [← calculation]
      exact add_immediate (-2016) (.Regidx 17) (.Regidx 17) 4096#64 rd rfl)
  let w := advanceData v (sitePC base 47) .x17 (stateBase p initial + 0x820#64)
  have three : BodyReplay base (returnPC initial) v [callerEvent base 46] w ∧ Cursor p initial base 47 w :=
    two.2.written (j := 47) entry .x17 (stateBase p initial + 0x820#64) rfl (by decide) (by decide) rfl 0 rfl (by
      let ready := put v .nextPC (sitePC base 47)
      have hs : ready.regs.get? .x25 = some (stateBase p initial) := by
        unfold ready v u advanceData
        repeat rw [read_put_other _ _ _ _ (by decide)]
        exact state
      have ho : ready.regs.get? .x17 = some 0x820#64 :=
        prepared_read _ (by decide) (written_value _ _ (by decide))
      have rs : (rX_bits (.Regidx 25)).run ready = .ok (stateBase p initial) ready := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x25 _ hs]
      have ro : (rX_bits (.Regidx 17)).run ready = .ok 0x820#64 ready := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x17 _ ho]
      change (execute_RTYPE (.Regidx 25) (.Regidx 17) (.Regidx 17) .ADD).run ready = _
      simp only [execute_RTYPE, run_bind, run_pure, rs, ro]
      rw [BitVec.add_comm (0x820#64) (stateBase p initial)]
      rfl)
  refine ⟨w, one.1.append (two.1.append three.1), three.2, written_value _ _ (by decide), ?_, ?_⟩
  · unfold w v u advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
  · intro r hpc hn h17
    unfold w v u advanceData
    repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h17]


theorem select_prefix_bounded {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 38 s)
    (state : s.regs.get? .x25 = some (stateBase p initial))
    (family : s.regs.get? .x5 = some (candidate p initial).family) :
    ∃ t trace plen, BodyReplay base (returnPC initial) s trace t ∧ Cursor p initial base 48 t ∧ trace.length ≤ 10 ∧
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
    · simp only [List.length_append, List.length_cons, List.length_nil]; decide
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
    · simp only [List.length_append, List.length_cons, List.length_nil]; decide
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

theorem scan_setup_exact {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 48 s)
    (state : s.regs.get? .x25 = some (stateBase p initial)) :
    ∃ t, BodyReplay base (returnPC initial) s [callerEvent base 48, callerEvent base 49, callerEvent base 50, callerEvent base 51, callerEvent base 52, callerEvent base 53] t ∧ Cursor p initial base 54 t ∧
      t.regs.get? .x20 = some (tableBase p initial) ∧ t.regs.get? .x21 = some 442#64 ∧
      t.regs.get? .x22 = some 0#64 ∧ t.regs.get? .x23 = some 0#64 ∧
      t.regs.get? .x24 = s.regs.get? .x24 ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x17 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → t.regs.get? r = s.regs.get? r := by
  let u := advanceData s (sitePC base 49) .x17 4096#64
  have one : BodyReplay base (returnPC initial) s [callerEvent base 48] u ∧ Cursor p initial base 49 u :=
    cursor.written (j := 49) entry .x17 4096#64 rfl (by decide) (by decide) rfl 0 rfl (by rfl)
  let v := advanceData u (sitePC base 50) .x17 0x830#64
  have two : BodyReplay base (returnPC initial) u [callerEvent base 49] v ∧ Cursor p initial base 50 v :=
    one.2.written (j := 50) entry .x17 0x830#64 rfl (by decide) (by decide) rfl 0 rfl (by
      let ready := put u .nextPC (sitePC base 50)
      have known : ready.regs.get? .x17 = some 4096#64 :=
        prepared_read _ (by decide) (written_value _ _ (by decide))
      have rd : (rX_bits (.Regidx 17)).run ready = .ok 4096#64 ready := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x17 _ known]
      have calculation : 4096#64 + ((-2000 : BitVec 12).signExtend 64) = 0x830#64 := by bv_decide
      rw [← calculation]
      exact add_immediate (-2000) (.Regidx 17) (.Regidx 17) 4096#64 rd rfl)
  let w := advanceData v (sitePC base 51) .x20 (tableBase p initial)
  have three : BodyReplay base (returnPC initial) v [callerEvent base 50] w ∧ Cursor p initial base 51 w :=
    two.2.written (j := 51) entry .x20 (tableBase p initial) rfl (by decide) (by decide) rfl 0 rfl (by
      let ready := put v .nextPC (sitePC base 51)
      have hs : ready.regs.get? .x25 = some (stateBase p initial) := by
        unfold ready v u advanceData
        repeat rw [read_put_other _ _ _ _ (by decide)]
        exact state
      have ho : ready.regs.get? .x17 = some 0x830#64 :=
        prepared_read _ (by decide) (written_value _ _ (by decide))
      have rs : (rX_bits (.Regidx 25)).run ready = .ok (stateBase p initial) ready := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x25 _ hs]
      have ro : (rX_bits (.Regidx 17)).run ready = .ok 0x830#64 ready := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x17 _ ho]
      change (execute_RTYPE (.Regidx 17) (.Regidx 25) (.Regidx 20) .ADD).run ready = _
      simp only [execute_RTYPE, run_bind, run_pure, rs, ro]
      rfl)
  let x := advanceData w (sitePC base 52) .x21 442#64
  have four : BodyReplay base (returnPC initial) w [callerEvent base 51] x ∧ Cursor p initial base 52 x :=
    three.2.written (j := 52) entry .x21 442#64 rfl (by decide) (by decide) rfl 0 rfl (by rfl)
  let y := advanceData x (sitePC base 53) .x22 0#64
  have five : BodyReplay base (returnPC initial) x [callerEvent base 52] y ∧ Cursor p initial base 53 y :=
    four.2.written (j := 53) entry .x22 0#64 rfl (by decide) (by decide) rfl 0 rfl (by rfl)
  let z := advanceData y (sitePC base 54) .x23 0#64
  have six : BodyReplay base (returnPC initial) y [callerEvent base 53] z ∧ Cursor p initial base 54 z :=
    five.2.written (j := 54) entry .x23 0#64 rfl (by decide) (by decide) rfl 0 rfl (by rfl)
  refine ⟨z, one.1.append (two.1.append (three.1.append (four.1.append (five.1.append six.1)))), six.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold z y x
    repeat rw [written_read _ _ (by decide) (by decide) (by decide)]
    exact written_value _ _ (by decide)
  · unfold z y
    repeat rw [written_read _ _ (by decide) (by decide) (by decide)]
    exact written_value _ _ (by decide)
  · unfold z
    rw [written_read _ _ (by decide) (by decide) (by decide)]
    exact written_value _ _ (by decide)
  · exact written_value _ _ (by decide)
  · unfold z y x w v u advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]

  · intro r hpc hn h17 h20 h21 h22 h23
    unfold z y x w v u advanceData
    repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h17] | rw [read_put_other _ _ _ _ h20] | rw [read_put_other _ _ _ _ h21] | rw [read_put_other _ _ _ _ h22] | rw [read_put_other _ _ _ _ h23]

theorem family_scan_exit_bounded {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (excluded bucket : Address) (cursor : Cursor p initial base 38 s)
    (state : s.regs.get? .x25 = some (stateBase p initial))
    (family : s.regs.get? .x5 = some (candidate p initial).family)
    (excludedReg : s.regs.get? .x19 = some excluded)
    (candidateReg : s.regs.get? .x9 = some (candidateBase initial))
    (wanted : s.regs.get? .x18 = some bucket) :
    ∃ t trace, Replay base (returnPC initial) s trace t ∧ trace.length ≤ 95075 ∧ Frame p initial t ∧
      t.regs.get? .PC = some (returnPC initial) ∧
      t.regs.get? .x10 = some (if within (policy p initial) (referenceCounts p initial excluded bucket) then 1#64 else 0#64) ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr t i = Discv5.Bucket.RISCV64.savedGpr initial i) := by
  obtain ⟨u, selectTrace, plen, selectRun, selectCursor, selectBound, prefixReg, prefixEq, kept⟩ := select_prefix_bounded entry cursor state family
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
  obtain ⟨t, tail, exit, exitBound, frame, pc, value, sp, saved⟩ := scan_reference_exit_bounded entry plen excluded bucket bits prefixEq setupCursor slot ve vc (prefixKept.trans prefixReg) vs vw count total sub
  exact ⟨t, _, selectRun.toReplay.append (setupRun.toReplay.append exit), (by simp only [List.map_cons, List.map_nil, List.length_append, List.length_cons, List.length_nil, List.length_map]; omega), frame, pc, value, sp, saved⟩

theorem candidate_scan_exit_bounded {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (excluded bucket : Address) (cursor : Cursor p initial base 37 s)
    (state : s.regs.get? .x25 = some (stateBase p initial))
    (excludedReg : s.regs.get? .x19 = some excluded)
    (candidateReg : s.regs.get? .x9 = some (candidateBase initial))
    (wanted : s.regs.get? .x18 = some bucket) :
    ∃ t trace, Replay base (returnPC initial) s trace t ∧ trace.length ≤ 95076 ∧ Frame p initial t ∧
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
  obtain ⟨t, tail, exit, exitBound, frame, pc, result, sp, saved⟩ := family_scan_exit_bounded entry excluded bucket first.2 us uf ue uc uw
  exact ⟨t, _, first.1.toReplay.append exit, (by simp only [List.map_cons, List.map_nil, List.length_append, List.length_cons, List.length_nil]; omega), frame, pc, result, sp, saved⟩

theorem candidate_lan_run_bounded {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 35 s)
    (candidate : s.regs.get? .x10 = some (candidateBase initial)) :
    ∃ final trace, Replay base (returnPC initial) s trace final ∧ Cursor p initial base 36 final ∧
      final.regs.get? .x10 = some (Discv5.IPLAN.reference
        (Discv5.IPLAN.RISCV64.family (view p (enterLAN s base)) (candidateBase initial))
        (Discv5.IPLAN.RISCV64.address (view p (enterLAN s base)) (candidateBase initial))) ∧
      trace.length ≤ 34 ∧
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
  · simp only [List.map_cons, List.map_nil, List.length_append, List.length_cons, List.length_nil, List.length_map]; omega
  · intro r untouched notLink
    have notPC : r ≠ .PC := by intro eq; subst r; cases untouched
    have notNext : r ≠ .nextPC := by intro eq; subst r; cases untouched
    rw [kept.registers r untouched]
    unfold enterLAN advanceData
    repeat first | rw [read_put_other _ _ _ _ notPC] | rw [read_put_other _ _ _ _ notNext] |
      rw [read_put_other _ _ _ _ notLink]


theorem candidate_LAN_exit_bounded {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 35 s)
    (candidateReg : s.regs.get? .x10 = some (candidateBase initial))
    (isLAN : Discv5.IPLAN.reference (candidate p initial).family (candidate p initial).address ≠ 0#64) :
    ∃ final trace, Replay base (returnPC initial) s trace final ∧ trace.length ≤ 51 ∧ Frame p initial final ∧
      final.regs.get? .PC = some (returnPC initial) ∧ final.regs.get? .x10 = some 1#64 ∧
      final.regs.get? .x2 = initial.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr final i = Discv5.Bucket.RISCV64.savedGpr initial i) := by
  obtain ⟨u, tr, run, atResult, result, bound, kept⟩ := candidate_lan_run_bounded entry cursor candidateReg
  rw [candidate_lan_reference entry cursor] at result
  let value := Discv5.IPLAN.reference (candidate p initial).family (candidate p initial).address
  have gate := candidate_lan_result_gate entry atResult value result
  rw [if_neg isLAN] at gate
  obtain ⟨final, exit, frame, pc, value, sp, saved⟩ := disabled_exit_exact entry gate.2
  exact ⟨final, _, run.append (gate.1.toReplay.append exit.toReplay), (by simp only [List.map_append, List.map_cons, List.map_nil, List.length_append, List.length_cons, List.length_nil, List.length_map, exit_trace_length]; omega), frame, pc, value, sp, saved⟩


theorem candidate_nonLAN_continue_bounded {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 35 s)
    (candidateReg : s.regs.get? .x10 = some (candidateBase initial))
    (nonLAN : Discv5.IPLAN.reference (candidate p initial).family (candidate p initial).address = 0#64) :
    ∃ final trace, Replay base (returnPC initial) s trace final ∧ Cursor p initial base 37 final ∧ trace.length ≤ 35 ∧
      ∀ r, Discv5.IPLAN.RISCV64.writable r = false → r ≠ .x1 → final.regs.get? r = s.regs.get? r := by
  obtain ⟨u, tr, run, atResult, result, bound, kept⟩ := candidate_lan_run_bounded entry cursor candidateReg
  rw [candidate_lan_reference entry cursor, nonLAN] at result
  have gate := candidate_lan_result_gate entry atResult 0#64 result
  let t := advance u (sitePC base 37)
  refine ⟨t, _, run.append gate.1.toReplay, gate.2, ?_, ?_⟩
  · simp only [List.map_cons, List.map_nil, List.length_append, List.length_cons, List.length_nil]; omega
  · intro r hw h1
    have hpc : r ≠ .PC := by intro eq; subst r; cases hw
    have hn : r ≠ .nextPC := by intro eq; subst r; cases hw
    unfold t advance
    repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn]
    exact kept r hw h1

theorem policy_lan_address_exact {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 29 s)
    (state : s.regs.get? .x25 = some (stateBase p initial)) :
    ∃ t, BodyReplay base (returnPC initial) s [callerEvent base 29, callerEvent base 30, callerEvent base 31] t ∧ Cursor p initial base 32 t ∧
      t.regs.get? .x17 = some (stateBase p initial + 0x828#64) ∧
      t.regs.get? .x5 = s.regs.get? .x5 ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x17 → t.regs.get? r = s.regs.get? r := by
  let u := advanceData s (sitePC base 30) .x17 4096#64
  have one : BodyReplay base (returnPC initial) s [callerEvent base 29] u ∧ Cursor p initial base 30 u :=
    cursor.written (j := 30) entry .x17 4096#64 rfl (by decide) (by decide) rfl 0 rfl (by rfl)
  let v := advanceData u (sitePC base 31) .x17 0x828#64
  have two : BodyReplay base (returnPC initial) u [callerEvent base 30] v ∧ Cursor p initial base 31 v :=
    one.2.written (j := 31) entry .x17 0x828#64 rfl (by decide) (by decide) rfl 0 rfl (by
      let ready := put u .nextPC (sitePC base 31)
      have known : ready.regs.get? .x17 = some 4096#64 :=
        prepared_read _ (by decide) (written_value _ _ (by decide))
      have rd : (rX_bits (.Regidx 17)).run ready = .ok 4096#64 ready := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x17 _ known]
      have calculation : 4096#64 + ((-2008 : BitVec 12).signExtend 64) = 0x828#64 := by bv_decide
      rw [← calculation]
      exact add_immediate (-2008) (.Regidx 17) (.Regidx 17) 4096#64 rd rfl)
  let w := advanceData v (sitePC base 32) .x17 (stateBase p initial + 0x828#64)
  have three : BodyReplay base (returnPC initial) v [callerEvent base 31] w ∧ Cursor p initial base 32 w :=
    two.2.written (j := 32) entry .x17 (stateBase p initial + 0x828#64) rfl (by decide) (by decide) rfl 0 rfl (by
      let ready := put v .nextPC (sitePC base 32)
      have hs : ready.regs.get? .x25 = some (stateBase p initial) := by
        unfold ready v u advanceData
        repeat rw [read_put_other _ _ _ _ (by decide)]
        exact state
      have ho : ready.regs.get? .x17 = some 0x828#64 :=
        prepared_read _ (by decide) (written_value _ _ (by decide))
      have rs : (rX_bits (.Regidx 25)).run ready = .ok (stateBase p initial) ready := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x25 _ hs]
      have ro : (rX_bits (.Regidx 17)).run ready = .ok 0x828#64 ready := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x17 _ ho]
      change (execute_RTYPE (.Regidx 25) (.Regidx 17) (.Regidx 17) .ADD).run ready = _
      simp only [execute_RTYPE, run_bind, run_pure, rs, ro]
      rw [BitVec.add_comm (0x828#64) (stateBase p initial)]
      rfl)
  refine ⟨w, one.1.append (two.1.append three.1), three.2, written_value _ _ (by decide), ?_, ?_⟩
  · unfold w v u advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
  · intro r hpc hn h17
    unfold w v u advanceData
    repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h17]

theorem lan_policy_exit_bounded {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (excluded bucket : Address) (cursor : Cursor p initial base 29 s)
    (state : s.regs.get? .x25 = some (stateBase p initial))
    (excludedReg : s.regs.get? .x19 = some excluded)
    (candidateReg : s.regs.get? .x9 = some (candidateBase initial))
    (wanted : s.regs.get? .x18 = some bucket) :
    ∃ t trace, Replay base (returnPC initial) s trace t ∧ trace.length ≤ 95117 ∧ Frame p initial t ∧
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
      obtain ⟨y, trY, runY, curY, candidateBound, keepY⟩ := candidate_nonLAN_continue_bounded entry arg.2 xc nonLAN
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
      obtain ⟨t, tail, exit, scanBound, frame, pc, result, sp, saved⟩ := candidate_scan_exit_bounded entry excluded bucket curY ys ye yc yw
      refine ⟨t, _, run.toReplay.append (load.1.toReplay.append (gate.1.toReplay.append (arg.1.toReplay.append (runY.append exit)))), ?_, frame, pc, ?_, sp, saved⟩
      · simp only [List.map_cons, List.map_nil, List.length_append, List.length_cons, List.length_nil]; omega
      · simpa [flag, zero, Endpoint.isLAN, nonLAN] using result
    | inr yesLAN =>
      have notZero : Discv5.IPLAN.reference (candidate p initial).family (candidate p initial).address ≠ 0#64 := by rw [yesLAN]; decide
      obtain ⟨t, tail, exit, exitBound, frame, pc, result, sp, saved⟩ := candidate_LAN_exit_bounded entry arg.2 xc notZero
      refine ⟨t, _, run.toReplay.append (load.1.toReplay.append (gate.1.toReplay.append (arg.1.toReplay.append exit))), ?_, frame, pc, ?_, sp, saved⟩
      · simp only [List.map_cons, List.map_nil, List.length_append, List.length_cons, List.length_nil]; omega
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
    obtain ⟨t, tail, exit, scanBound, frame, pc, result, sp, saved⟩ := candidate_scan_exit_bounded entry excluded bucket gate.2 ws we wc ww
    refine ⟨t, _, run.toReplay.append (load.1.toReplay.append (gate.1.toReplay.append exit)), ?_, frame, pc, ?_, sp, saved⟩
    · simp only [List.map_cons, List.map_nil, List.length_append, List.length_cons, List.length_nil]; omega
    · simpa [flag, zero] using result

private theorem address_immediate (s : Machine) (reg : s.regs.get? .x17 = some 4096#64) :
  (executeScalar (.ITYPE (-2040, .Regidx 17, .Regidx 17, .ADDI))).run s =
    .ok (.Retire_Success ()) (put s .x17 0x808#64) := by
  have rd : (rX_bits (.Regidx 17)).run s = .ok 4096#64 s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x17 _ reg]
  have calculation : 4096#64 + ((-2040 : BitVec 12).signExtend 64) = 0x808#64 := by bv_decide
  rw [← calculation]
  exact add_immediate (-2040) (.Regidx 17) (.Regidx 17) 4096#64 rd rfl

private theorem address_step {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 20 s)
    (known : s.regs.get? .x17 = some 4096#64) :
    BodyReplay base (returnPC initial) s [callerEvent base 20]
        (advanceData s (sitePC base 21) .x17 0x808#64) ∧
      Cursor p initial base 21 (advanceData s (sitePC base 21) .x17 0x808#64) := by
  apply cursor.written (j := 21) entry .x17 0x808#64 rfl (by decide) (by decide) rfl 0 rfl
  exact address_immediate _ (prepared_read _ (by decide) known)

theorem policy_address_exact {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 19 s)
    (state : s.regs.get? .x25 = some (stateBase p initial)) :
    ∃ t, BodyReplay base (returnPC initial) s [callerEvent base 19, callerEvent base 20, callerEvent base 21] t ∧ Cursor p initial base 22 t ∧
      t.regs.get? .x17 = some (stateBase p initial + 0x808#64) ∧
      t.regs.get? .x25 = some (stateBase p initial) ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x17 → t.regs.get? r = s.regs.get? r := by
  let u := advanceData s (sitePC base 20) .x17 4096#64
  have one : BodyReplay base (returnPC initial) s [callerEvent base 19] u ∧ Cursor p initial base 20 u :=
    cursor.written (j := 20) entry .x17 4096#64 rfl (by decide) (by decide) rfl 0 rfl (by rfl)
  let v := advanceData u (sitePC base 21) .x17 0x808#64
  have two : BodyReplay base (returnPC initial) u [callerEvent base 20] v ∧ Cursor p initial base 21 v :=
    address_step entry one.2 (written_value (s := s) _ _ (by decide))
  let w := advanceData v (sitePC base 22) .x17 (stateBase p initial + 0x808#64)
  have three : BodyReplay base (returnPC initial) v [callerEvent base 21] w ∧ Cursor p initial base 22 w :=
    two.2.written (j := 22) entry .x17 (stateBase p initial + 0x808#64) rfl (by decide) (by decide) rfl 0 rfl (by
      let ready := put v .nextPC (sitePC base 22)
      have hs : ready.regs.get? .x25 = some (stateBase p initial) := by
        unfold ready v u advanceData
        repeat rw [read_put_other _ _ _ _ (by decide)]
        exact state
      have ho : ready.regs.get? .x17 = some 0x808#64 :=
        prepared_read _ (by decide) (written_value _ _ (by decide))
      have rs : (rX_bits (.Regidx 25)).run ready = .ok (stateBase p initial) ready := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x25 _ hs]
      have ro : (rX_bits (.Regidx 17)).run ready = .ok 0x808#64 ready := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x17 _ ho]
      change (execute_RTYPE (.Regidx 25) (.Regidx 17) (.Regidx 17) .ADD).run ready = _
      simp only [execute_RTYPE, run_bind, run_pure, rs, ro]
      rw [BitVec.add_comm (0x808#64) (stateBase p initial)]
      rfl)
  refine ⟨w, one.1.append (two.1.append three.1), three.2, written_value _ _ (by decide), ?_, ?_⟩
  · unfold w v u advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact state
  · intro r hpc hn h17
    unfold w v u advanceData
    repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h17]

theorem policy_second_address_exact {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 23 s)
    (state : s.regs.get? .x25 = some (stateBase p initial)) :
    ∃ t, BodyReplay base (returnPC initial) s [callerEvent base 23, callerEvent base 24, callerEvent base 25] t ∧ Cursor p initial base 26 t ∧
      t.regs.get? .x17 = some (stateBase p initial + 0x810#64) ∧
      t.regs.get? .x5 = s.regs.get? .x5 ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x17 → t.regs.get? r = s.regs.get? r := by
  let u := advanceData s (sitePC base 24) .x17 4096#64
  have one : BodyReplay base (returnPC initial) s [callerEvent base 23] u ∧ Cursor p initial base 24 u :=
    cursor.written (j := 24) entry .x17 4096#64 rfl (by decide) (by decide) rfl 0 rfl (by rfl)
  let v := advanceData u (sitePC base 25) .x17 0x810#64
  have two : BodyReplay base (returnPC initial) u [callerEvent base 24] v ∧ Cursor p initial base 25 v :=
    one.2.written (j := 25) entry .x17 0x810#64 rfl (by decide) (by decide) rfl 0 rfl (by
      let ready := put u .nextPC (sitePC base 25)
      have known : ready.regs.get? .x17 = some 4096#64 :=
        prepared_read _ (by decide) (written_value _ _ (by decide))
      have rd : (rX_bits (.Regidx 17)).run ready = .ok 4096#64 ready := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x17 _ known]
      have calculation : 4096#64 + ((-2032 : BitVec 12).signExtend 64) = 0x810#64 := by bv_decide
      rw [← calculation]
      exact add_immediate (-2032) (.Regidx 17) (.Regidx 17) 4096#64 rd rfl)
  let w := advanceData v (sitePC base 26) .x17 (stateBase p initial + 0x810#64)
  have three : BodyReplay base (returnPC initial) v [callerEvent base 25] w ∧ Cursor p initial base 26 w :=
    two.2.written (j := 26) entry .x17 (stateBase p initial + 0x810#64) rfl (by decide) (by decide) rfl 0 rfl (by
      let ready := put v .nextPC (sitePC base 26)
      have hs : ready.regs.get? .x25 = some (stateBase p initial) := by
        unfold ready v u advanceData
        repeat rw [read_put_other _ _ _ _ (by decide)]
        exact state
      have ho : ready.regs.get? .x17 = some 0x810#64 :=
        prepared_read _ (by decide) (written_value _ _ (by decide))
      have rs : (rX_bits (.Regidx 25)).run ready = .ok (stateBase p initial) ready := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x25 _ hs]
      have ro : (rX_bits (.Regidx 17)).run ready = .ok 0x810#64 ready := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x17 _ ho]
      change (execute_RTYPE (.Regidx 25) (.Regidx 17) (.Regidx 17) .ADD).run ready = _
      simp only [execute_RTYPE, run_bind, run_pure, rs, ro]
      rw [BitVec.add_comm (0x810#64) (stateBase p initial)]
      rfl)
  refine ⟨w, one.1.append (two.1.append three.1), three.2, written_value _ _ (by decide), ?_, ?_⟩
  · unfold w v u advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
  · intro r hpc hn h17
    unfold w v u advanceData
    repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h17]

theorem disabled_policy_path_bounded {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 19 s)
    (state : s.regs.get? .x25 = some (stateBase p initial))
    (limitsZero :
      mappedBytes (view p initial) ((policyLoan p initial).base + (0 : BitVec 12).signExtend 64) 8 |||
      mappedBytes (view p initial) ((stateBase p initial + 0x810#64) + (0 : BitVec 12).signExtend 64) 8 = 0#64) :
    ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧ trace.length ≤ 26 ∧ Frame p initial t ∧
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
    (by simp only [List.length_append, List.length_cons, List.length_nil, exit_trace_length]; decide), frame, pc, result, sp, saved⟩

theorem policy_path_exit_bounded {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (excluded bucket : Address) (cursor : Cursor p initial base 19 s)
    (state : s.regs.get? .x25 = some (stateBase p initial))
    (excludedReg : s.regs.get? .x19 = some excluded)
    (candidateReg : s.regs.get? .x9 = some (candidateBase initial))
    (wanted : s.regs.get? .x18 = some bucket) :
    ∃ t trace, Replay base (returnPC initial) s trace t ∧ trace.length ≤ 95127 ∧ Frame p initial t ∧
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
  · obtain ⟨t, trace, run, bound, frame, pc, result, sp, saved⟩ := disabled_policy_path_bounded entry cursor state zero
    have both := (limits_or_zero a b).mp zero
    rw [aa] at both
    rw [bb] at both
    refine ⟨t, _, run.toReplay, (by simp only [List.length_map]; omega), frame, pc, ?_, sp, saved⟩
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
    obtain ⟨t, trace, rest, bound, frame, pc, result, sp, saved⟩ := lan_policy_exit_bounded entry excluded bucket gate.2 zs ze zc zw
    refine ⟨t, _, runU.toReplay.append (stepV.1.toReplay.append (runW.toReplay.append (stepX.1.toReplay.append (stepY.1.toReplay.append (gate.1.toReplay.append rest))))), (by simp only [List.map_cons, List.map_nil, List.length_append, List.length_cons, List.length_nil]; omega), frame, pc, ?_, sp, saved⟩
    have notBoth : ¬ ((policy p initial).bucketLimit = 0#64 ∧ (policy p initial).tableLimit = 0#64) := by
      intro h
      apply zero
      apply (limits_or_zero a b).mpr
      exact ⟨aa.trans h.1, bb.trans h.2⟩
    by_cases htable : (policy p initial).tableLimit = 0#64
    · have hbucket : (policy p initial).bucketLimit ≠ 0#64 := by intro h; exact notBoth ⟨h, htable⟩
      simpa [Policy.bypass, htable, hbucket] using result
    · simpa [Policy.bypass, htable] using result

private theorem push_keeps (p : Placement) (s : Machine) (base : Address) (n : Nat) (r : Register)
    (notPC : r ≠ .PC) (notNext : r ≠ .nextPC) (notSp : r ≠ .x2) :
    (pushState p s base n).regs.get? r = s.regs.get? r := by
  induction n with
  | zero =>
    unfold pushState allocation
    rw [read_put_other _ _ _ _ notPC, read_put_other _ _ _ _ notSp, read_put_other _ _ _ _ notNext]
  | succ n ih =>
    unfold pushState
    rw [read_put_other _ _ _ _ notPC, word_regs, read_put_other _ _ _ _ notNext, ih]

theorem save_arguments_exact {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ t, BodyReplay base (returnPC s) (pushState p s base 13) [callerEvent base 14, callerEvent base 15, callerEvent base 16, callerEvent base 17] t ∧ Cursor p s base 18 t ∧
      t.regs.get? .x26 = s.regs.get? .x10 ∧ t.regs.get? .x9 = s.regs.get? .x11 ∧
      t.regs.get? .x18 = s.regs.get? .x12 ∧ t.regs.get? .x19 = s.regs.get? .x13 := by
  let u := pushState p s base 13
  have x10 : u.regs.get? .x10 = s.regs.get? .x10 := push_keeps p s base 13 .x10 (by decide) (by decide) (by decide)
  have x11 : u.regs.get? .x11 = s.regs.get? .x11 := push_keeps p s base 13 .x11 (by decide) (by decide) (by decide)
  have x12 : u.regs.get? .x12 = s.regs.get? .x12 := push_keeps p s base 13 .x12 (by decide) (by decide) (by decide)
  have x13 : u.regs.get? .x13 = s.regs.get? .x13 := push_keeps p s base 13 .x13 (by decide) (by decide) (by decide)
  let v := advanceData u (sitePC base 15) .x26 ((s.regs.get? .x10).getD 0)
  have k14 : u.regs.get? .x10 = some ((s.regs.get? .x10).getD 0) := by
    exact x10.trans entry.contextReg
  have p14 : BodyReplay base (returnPC s) u [callerEvent base 14] v ∧ Cursor p s base 15 v :=
    (prepared_cursor entry).written entry .x26 ((s.regs.get? .x10).getD 0) rfl (by decide) (by decide) rfl 0 rfl (by
      let ready := put u .nextPC (sitePC base 15)
      have h := prepared_read (sitePC base 15) (by decide : Register.x10 ≠ .nextPC) k14
      have rd : (rX_bits (.Regidx 10)).run ready = .ok ((s.regs.get? .x10).getD 0) ready := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x10 _ h]
      change (execute_RTYPE (.Regidx 10) (.Regidx 0) (.Regidx 26) .ADD).run ready = _
      simp only [execute_RTYPE, run_bind, run_pure, rd,
        show (rX_bits (.Regidx 0)).run ready = .ok 0#64 ready from rfl, BitVec.zero_add]
      rfl)
  let w := advanceData v (sitePC base 16) .x9 ((s.regs.get? .x11).getD 0)
  have k15 : v.regs.get? .x11 = some ((s.regs.get? .x11).getD 0) := by
    unfold v advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact x11.trans entry.candidateReg
  have p15 : BodyReplay base (returnPC s) v [callerEvent base 15] w ∧ Cursor p s base 16 w :=
    (p14.2).written entry .x9 ((s.regs.get? .x11).getD 0) rfl (by decide) (by decide) rfl 0 rfl (by
      let ready := put v .nextPC (sitePC base 16)
      have h := prepared_read (sitePC base 16) (by decide : Register.x11 ≠ .nextPC) k15
      have rd : (rX_bits (.Regidx 11)).run ready = .ok ((s.regs.get? .x11).getD 0) ready := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x11 _ h]
      change (execute_RTYPE (.Regidx 11) (.Regidx 0) (.Regidx 9) .ADD).run ready = _
      simp only [execute_RTYPE, run_bind, run_pure, rd,
        show (rX_bits (.Regidx 0)).run ready = .ok 0#64 ready from rfl, BitVec.zero_add]
      rfl)
  let x := advanceData w (sitePC base 17) .x18 ((s.regs.get? .x12).getD 0)
  have k16 : w.regs.get? .x12 = some ((s.regs.get? .x12).getD 0) := by
    unfold w v advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact x12.trans entry.bucketReg
  have p16 : BodyReplay base (returnPC s) w [callerEvent base 16] x ∧ Cursor p s base 17 x :=
    (p15.2).written entry .x18 ((s.regs.get? .x12).getD 0) rfl (by decide) (by decide) rfl 0 rfl (by
      let ready := put w .nextPC (sitePC base 17)
      have h := prepared_read (sitePC base 17) (by decide : Register.x12 ≠ .nextPC) k16
      have rd : (rX_bits (.Regidx 12)).run ready = .ok ((s.regs.get? .x12).getD 0) ready := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x12 _ h]
      change (execute_RTYPE (.Regidx 12) (.Regidx 0) (.Regidx 18) .ADD).run ready = _
      simp only [execute_RTYPE, run_bind, run_pure, rd,
        show (rX_bits (.Regidx 0)).run ready = .ok 0#64 ready from rfl, BitVec.zero_add]
      rfl)
  let y := advanceData x (sitePC base 18) .x19 ((s.regs.get? .x13).getD 0)
  have k17 : x.regs.get? .x13 = some ((s.regs.get? .x13).getD 0) := by
    unfold x w v advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact x13.trans entry.excludeReg
  have p17 : BodyReplay base (returnPC s) x [callerEvent base 17] y ∧ Cursor p s base 18 y :=
    (p16.2).written entry .x19 ((s.regs.get? .x13).getD 0) rfl (by decide) (by decide) rfl 0 rfl (by
      let ready := put x .nextPC (sitePC base 18)
      have h := prepared_read (sitePC base 18) (by decide : Register.x13 ≠ .nextPC) k17
      have rd : (rX_bits (.Regidx 13)).run ready = .ok ((s.regs.get? .x13).getD 0) ready := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x13 _ h]
      change (execute_RTYPE (.Regidx 13) (.Regidx 0) (.Regidx 19) .ADD).run ready = _
      simp only [execute_RTYPE, run_bind, run_pure, rd,
        show (rX_bits (.Regidx 0)).run ready = .ok 0#64 ready from rfl, BitVec.zero_add]
      rfl)
  refine ⟨y, p14.1.append (p15.1.append (p16.1.append p17.1)), p17.2, ?_, ?_, ?_, ?_⟩
  · unfold y x w v advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
    exact entry.contextReg.symm
  · unfold y x w v advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
    exact entry.candidateReg.symm
  · unfold y x w v advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
    exact entry.bucketReg.symm
  · unfold y x w v advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
    exact entry.excludeReg.symm

theorem function_run_bounded {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ t trace, Replay base (returnPC s) s trace t ∧ trace.length ≤ 95146 ∧ Frame p s t ∧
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
  obtain ⟨t, tail, rest, bound, frame, pc, value, sp, saved⟩ := policy_path_exit_bounded entry _ _ load.2 stateV excludedV candidateV wantedV
  refine ⟨t, _, (entry_path entry).toReplay.append (run.toReplay.append (load.1.toReplay.append rest)), ?_, frame, pc, ?_, sp, saved⟩
  · simp only [List.length_append, List.length_map, List.length_cons, List.length_nil, spillTrace, List.length_map, List.length_finRange]; omega
  · exact value

theorem replay_observation_bound {p : Placement} {s u : Machine} {base : Address} {seen : List Event}
    (entry : Entry p s base) (steps : Replay base (returnPC s) s seen u) :
    seen.length ≤ 95146 := by
  obtain ⟨t, trace, run, bound, frame, returned, value, sp, saved⟩ := function_run_bounded entry
  have short := partial_bounded_by_completed entry run returned steps
  omega

end Discv5.IPFits.RISCV64
