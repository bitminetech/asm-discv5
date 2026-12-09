import Proofs.Discv5IPFitsRISCV64Scan

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

namespace Discv5.IPFits.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

theorem table_limit_path {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 81 s)
    (state : s.regs.get? .x25 = some (stateBase p initial)) (count : Address)
    (countReg : s.regs.get? .x22 = some count) :
    let limit := mappedBytes (view p initial) ((stateBase p initial + 0x810#64) + (0 : BitVec 12).signExtend 64) 8
    let next : Index := if limit = 0#64 then 87 else if limit.toNat ≤ count.toNat then 94 else 87
    ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧ Cursor p initial base next t ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x17 → r ≠ .x5 → t.regs.get? r = s.regs.get? r := by
  obtain ⟨u, tr, run, atLoad, addr, _, kept⟩ := table_limit_address entry cursor state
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
    Cursor p initial base (if limit = 0#64 then 87 else if limit.toNat ≤ count.toNat then 94 else 87) t ∧
    ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x17 → r ≠ .x5 → t.regs.get? r = s.regs.get? r
  by_cases zero : limit = 0#64
  · rw [if_pos zero] at gate
    let t := advance v (sitePC base 87)
    refine ⟨t, _, run.append (load.1.append gate.1), ?_, ?_⟩
    · simpa only [if_pos zero] using gate.2
    intro r hpc hn h17 h5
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
    refine ⟨t, _, run.append (load.1.append (gate.1.append compare.1)), ?_, ?_⟩
    · simpa only [if_neg zero] using compare.2
    · intro r hpc hn h17 h5
      unfold t advance
      repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn]
      exact keepW r hpc hn h17 h5


theorem bucket_limit_path {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 87 s)
    (state : s.regs.get? .x25 = some (stateBase p initial)) (count : Address)
    (countReg : s.regs.get? .x23 = some count) :
    let limit := mappedBytes (view p initial) (((policyLoan p initial).base) + (0 : BitVec 12).signExtend 64) 8
    let next : Index := if limit = 0#64 then 93 else if limit.toNat ≤ count.toNat then 94 else 93
    ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧ Cursor p initial base next t ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x17 → r ≠ .x5 → t.regs.get? r = s.regs.get? r := by
  obtain ⟨u, tr, run, atLoad, addr, _, kept⟩ := bucket_limit_address entry cursor state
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
    Cursor p initial base (if limit = 0#64 then 93 else if limit.toNat ≤ count.toNat then 94 else 93) t ∧
    ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x17 → r ≠ .x5 → t.regs.get? r = s.regs.get? r
  by_cases zero : limit = 0#64
  · rw [if_pos zero] at gate
    let t := advance v (sitePC base 93)
    refine ⟨t, _, run.append (load.1.append gate.1), ?_, ?_⟩
    · simpa only [if_pos zero] using gate.2
    intro r hpc hn h17 h5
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
    refine ⟨t, _, run.append (load.1.append (gate.1.append compare.1)), ?_, ?_⟩
    · simpa only [if_neg zero] using compare.2
    · intro r hpc hn h17 h5
      unfold t advance
      repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn]
      exact keepW r hpc hn h17 h5


theorem rejected_exit {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 94 s)
    (result : s.regs.get? .x10 = some 0#64) :
    ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧ Frame p initial t ∧
      t.regs.get? .PC = some (returnPC initial) ∧ t.regs.get? .x10 = some 0#64 ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr t i = Discv5.Bucket.RISCV64.savedGpr initial i) := by
  have pc : s.regs.get? .PC = some (base + 280#64) := cursor.pc
  obtain ⟨t, run, frame, pc', value, sp, saved⟩ := exit_fits entry cursor.frame pc cursor.stackReg cursor.spills
  exact ⟨t, _, run, frame, pc', value.trans result, sp, saved⟩

def acceptsLimit (limit count : Address) : Bool := limit == 0#64 || decide (count.toNat < limit.toNat)

theorem limit_next (limit count : Address) :
    (if limit = 0#64 then (87 : Index) else if limit.toNat ≤ count.toNat then 94 else 87) =
      if acceptsLimit limit count then 87 else 94 := by
  unfold acceptsLimit
  by_cases zero : limit = 0#64
  · simp [zero]
  · by_cases small : count.toNat < limit.toNat
    · have notLe : ¬ limit.toNat ≤ count.toNat := by omega
      simp [zero, small, notLe]
    · have ge : limit.toNat ≤ count.toNat := by omega
      simp [zero, small, ge]

theorem bucket_next (limit count : Address) :
    (if limit = 0#64 then (93 : Index) else if limit.toNat ≤ count.toNat then 94 else 93) =
      if acceptsLimit limit count then 93 else 94 := by
  unfold acceptsLimit
  by_cases zero : limit = 0#64
  · simp [zero]
  · by_cases small : count.toNat < limit.toNat
    · have notLe : ¬ limit.toNat ≤ count.toNat := by omega
      simp [zero, small, notLe]
    · have ge : limit.toNat ≤ count.toNat := by omega
      simp [zero, small, ge]


theorem limits_exit {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 80 s)
    (state : s.regs.get? .x25 = some (stateBase p initial)) (count bucketCount : Address)
    (countReg : s.regs.get? .x22 = some count) (bucketReg : s.regs.get? .x23 = some bucketCount) :
    ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧ Frame p initial t ∧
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
  obtain ⟨v, tableTrace, tableRun, tableCursor, tableKept⟩ := table_limit_path entry first.2 hs count hc
  rw [show (stateBase p initial + 0x810#64) + (0 : BitVec 12).signExtend 64 = stateBase p initial + 0x810#64 from BitVec.add_zero _] at tableCursor
  change Cursor p initial base (if table = 0#64 then 87 else if table.toNat ≤ count.toNat then 94 else 87) v at tableCursor
  rw [limit_next] at tableCursor
  have vr : v.regs.get? .x10 = some 0#64 := (tableKept .x10 (by decide) (by decide) (by decide) (by decide)).trans hr
  by_cases okTable : acceptsLimit table count = true
  · rw [okTable] at tableCursor
    have vs : v.regs.get? .x25 = some (stateBase p initial) := (tableKept .x25 (by decide) (by decide) (by decide) (by decide)).trans hs
    have vb : v.regs.get? .x23 = some bucketCount := (tableKept .x23 (by decide) (by decide) (by decide) (by decide)).trans hb
    obtain ⟨w, bucketTrace, bucketRun, bucketCursor, bucketKept⟩ := bucket_limit_path entry tableCursor vs bucketCount vb
    rw [show (policyLoan p initial).base + (0 : BitVec 12).signExtend 64 = (policyLoan p initial).base from BitVec.add_zero _] at bucketCursor
    change Cursor p initial base (if bucket = 0#64 then 93 else if bucket.toNat ≤ bucketCount.toNat then 94 else 93) w at bucketCursor
    rw [bucket_next] at bucketCursor
    have wr : w.regs.get? .x10 = some 0#64 := (bucketKept .x10 (by decide) (by decide) (by decide) (by decide)).trans vr
    by_cases okBucket : acceptsLimit bucket bucketCount = true
    · rw [okBucket] at bucketCursor
      obtain ⟨t, tail, exit, frame, pc, value, sp, saved⟩ := disabled_exit entry bucketCursor
      refine ⟨t, _, first.1.append (tableRun.append (bucketRun.append exit)), frame, pc, ?_, sp, saved⟩
      change t.regs.get? .x10 = some (if acceptsLimit table count && acceptsLimit bucket bucketCount then 1#64 else 0#64)
      simpa only [okTable, okBucket, Bool.true_and, if_true] using value
    · have bad : acceptsLimit bucket bucketCount = false := by cases h : acceptsLimit bucket bucketCount with
        | false => rfl
        | true => exact False.elim (okBucket h)
      rw [bad] at bucketCursor
      obtain ⟨t, tail, exit, frame, pc, value, sp, saved⟩ := rejected_exit entry bucketCursor wr
      refine ⟨t, _, first.1.append (tableRun.append (bucketRun.append exit)), frame, pc, ?_, sp, saved⟩
      change t.regs.get? .x10 = some (if acceptsLimit table count && acceptsLimit bucket bucketCount then 1#64 else 0#64)
      simpa only [okTable, bad, Bool.true_and, Bool.false_eq_true, if_false] using value
  · have bad : acceptsLimit table count = false := by cases h : acceptsLimit table count with
      | false => rfl
      | true => exact False.elim (okTable h)
    rw [bad] at tableCursor
    obtain ⟨t, tail, exit, frame, pc, value, sp, saved⟩ := rejected_exit entry tableCursor vr
    refine ⟨t, _, first.1.append (tableRun.append exit), frame, pc, ?_, sp, saved⟩
    change t.regs.get? .x10 = some (if acceptsLimit table count && acceptsLimit bucket bucketCount then 1#64 else 0#64)
    simpa only [bad, Bool.false_and, Bool.false_eq_true, if_false] using value


end Discv5.IPFits.RISCV64
