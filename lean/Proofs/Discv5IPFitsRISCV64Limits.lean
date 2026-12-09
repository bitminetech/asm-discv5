import Proofs.Discv5IPFitsRISCV64Slot

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

namespace Discv5.IPFits.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view put_replace)

theorem table_limit_address {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 81 s)
    (state : s.regs.get? .x25 = some (stateBase p initial)) :
    ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧ Cursor p initial base 84 t ∧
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
  refine ⟨w, _, one.1.append (two.1.append three.1), three.2, written_value _ _ (by decide), ?_, ?_⟩
  · unfold w v u advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
  · intro r hpc hn h17
    unfold w v u advanceData
    repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h17]

theorem read_table_limit {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 84 s)
    (pointer : s.regs.get? .x17 = some (stateBase p initial + 0x810#64)) :
    let location := (stateBase p initial + 0x810#64) + (0 : BitVec 12).signExtend 64
    let value := mappedBytes (view p initial) location 8
    let t := advanceData s (sitePC base 85) .x5 value
    BodyReplay base (returnPC initial) s [callerEvent base 84 location] t ∧
      Cursor p initial base 85 t := by
  let address := stateBase p initial + 0x810#64
  let location := address + (0 : BitVec 12).signExtend 64
  let value := mappedBytes (view p initial) location 8
  let ready := put s .nextPC (sitePC base 85)
  have h : ready.regs.get? .x17 = some address := prepared_read _ (by decide) pointer
  have read : (rX_bits (.Regidx 17)).run ready = .ok address ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x17 _ h]
  have frame := cursor.frame.put .nextPC (sitePC base 85) rfl
  have address_eq : address = (policyLoan p initial).base + BitVec.ofNat 64 8 := by
    change stateBase p initial + 0x810#64 = (stateBase p initial + 0x808#64) + 8#64
    rw [BitVec.add_assoc]
    rfl
  have location_eq : address + (0 : BitVec 12).signExtend 64 =
      (policyLoan p initial).base + BitVec.ofNat 64 8 :=
    (BitVec.add_zero address).trans address_eq
  have span : ∀ i < 8, InputData p initial (address + (0 : BitVec 12).signExtend 64 + BitVec.ofNat 64 i) := by
    intro i hi
    exact .inr (.inr (.inl (location_eq.symm ▸ policy_span entry 8 (by decide) i hi)))
  have aligned : (address + (0 : BitVec 12).signExtend 64).toNat % 8 = 0 :=
    location_eq.symm ▸ policy_aligned entry 8 (by decide) (by decide)
  have grant := load_input_word entry frame (.Regidx 17) address ((0 : BitVec 12).signExtend 64)
    read span aligned
  have same : mappedBytes (view p ready) location 8 = mappedBytes (view p initial) location 8 := by
    apply mapped_congr
    intro i hi
    exact input_unchanged entry frame (span i hi)
  rw [same] at grant
  have effect := execute_input_load 0 (.Regidx 17) (.Regidx 5) value grant (by rfl)
  have observed : effectiveAddress s (siteAt 84) = location := by
    change ((s.regs.get? .x17).getD 0) + 0#64 = location
    rw [pointer]
    rfl
  exact cursor.written entry .x5 value rfl (by decide) (by decide) rfl _ observed effect

theorem bucket_limit_address {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 87 s)
    (state : s.regs.get? .x25 = some (stateBase p initial)) :
    ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧ Cursor p initial base 90 t ∧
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
  refine ⟨w, _, one.1.append (two.1.append three.1), three.2, written_value _ _ (by decide), ?_, ?_⟩
  · unfold w v u advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
  · intro r hpc hn h17
    unfold w v u advanceData
    repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h17]

theorem read_bucket_limit {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 90 s)
    (pointer : s.regs.get? .x17 = some (stateBase p initial + 0x808#64)) :
    let location := (policyLoan p initial).base + (0 : BitVec 12).signExtend 64
    let value := mappedBytes (view p initial) location 8
    let t := advanceData s (sitePC base 91) .x5 value
    BodyReplay base (returnPC initial) s [callerEvent base 90 location] t ∧
      Cursor p initial base 91 t := by
  let address := (policyLoan p initial).base
  let location := address + (0 : BitVec 12).signExtend 64
  let value := mappedBytes (view p initial) location 8
  let ready := put s .nextPC (sitePC base 91)
  have h : ready.regs.get? .x17 = some address :=
    prepared_read _ (by decide) pointer
  have read : (rX_bits (.Regidx 17)).run ready = .ok address ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x17 _ h]
  have frame := cursor.frame.put .nextPC (sitePC base 91) rfl
  have span : ∀ i < 8, InputData p initial (address + (0 : BitVec 12).signExtend 64 + BitVec.ofNat 64 i) := by
    intro i hi
    exact .inr (.inr (.inl (by simpa [address] using policy_span entry 0 (by decide) i hi)))
  have aligned : (address + (0 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    simpa [address] using policy_aligned entry 0 (by decide) (by decide)
  have grant := load_input_word entry frame (.Regidx 17) address ((0 : BitVec 12).signExtend 64)
    read span aligned
  have same : mappedBytes (view p ready) location 8 = mappedBytes (view p initial) location 8 := by
    apply mapped_congr
    intro i hi
    exact input_unchanged entry frame (span i hi)
  rw [same] at grant
  have effect := execute_input_load 0 (.Regidx 17) (.Regidx 5) value grant (by rfl)
  have observed : effectiveAddress s (siteAt 90) = location := by
    change ((s.regs.get? .x17).getD 0) + 0#64 = location
    rw [pointer]
    rfl
  exact cursor.written entry .x5 value rfl (by decide) (by decide) rfl _ observed effect

theorem table_limit_zero_gate {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 85 s) (value : Address)
    (known : s.regs.get? .x5 = some value) :
    let next : Index := if value = 0#64 then 87 else 86
    let t := advance s (sitePC base next)
    BodyReplay base (returnPC initial) s [callerEvent base 85] t ∧ Cursor p initial base next t := by
  let ready := put s .nextPC (fallPC base 85)
  have current : ready.regs.get? .PC = some (sitePC base 85) :=
    prepared_read _ (by decide) cursor.pc
  have known' : ready.regs.get? .x5 = some value := prepared_read _ (by decide) known
  have read : (rX_bits (.Regidx 5)).run ready = .ok value ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x5 _ known']
  have zero : (rX_bits (.Regidx 0)).run ready = .ok 0#64 ready := rfl
  have dest := jump_eq base 85 87 8#64 (by decide)
  have taken : (execute_BTYPE 8 (.Regidx 0) (.Regidx 5) .BEQ).run ready =
      .ok (.Retire_Success ()) (if value = 0#64 then put ready .nextPC (sitePC base 87) else ready) := by
    simp only [execute_BTYPE, run_bind, read, zero, show sign_extend (m := 64) (8 : BitVec 13) = 8#64 from rfl]
    by_cases h : value = 0#64
    · have frame := cursor.frame.put .nextPC (fallPC base 85) rfl
      have allowed := permit_jump ready _ (site_even entry 87) (entry.platform.profile ready frame.stable).1
      simp only [h, beq_self_eq_true, if_true, run_pure, run_read ready .PC _ current, run_bind]
      change (jump_to (sitePC base 85 + 8#64)).run ready = _
      rw [dest]
      exact allowed
    · simp [h, RETIRE_SUCCESS]
  by_cases h : value = 0#64
  · simp only [h, if_true]
    apply cursor.branch (j := 87) entry rfl
    change (execute_BTYPE 8 (.Regidx 0) (.Regidx 5) .BEQ).run ready = _
    rw [taken, if_pos h]
    exact congrArg (EStateM.Result.ok (ExecutionResult.Retire_Success ())) (put_replace _ _ _ _)
  · simp only [h, if_false]
    apply cursor.branch (j := 86) entry rfl
    change (execute_BTYPE 8 (.Regidx 0) (.Regidx 5) .BEQ).run ready = _
    rw [taken, if_neg h]
    change EStateM.Result.ok (ExecutionResult.Retire_Success ()) (put s .nextPC (fallPC base 85)) = _
    rw [fall_eq base 85 86 rfl]


theorem bucket_limit_zero_gate {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 91 s) (value : Address)
    (known : s.regs.get? .x5 = some value) :
    let next : Index := if value = 0#64 then 93 else 92
    let t := advance s (sitePC base next)
    BodyReplay base (returnPC initial) s [callerEvent base 91] t ∧ Cursor p initial base next t := by
  let ready := put s .nextPC (fallPC base 91)
  have current : ready.regs.get? .PC = some (sitePC base 91) :=
    prepared_read _ (by decide) cursor.pc
  have known' : ready.regs.get? .x5 = some value := prepared_read _ (by decide) known
  have read : (rX_bits (.Regidx 5)).run ready = .ok value ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x5 _ known']
  have zero : (rX_bits (.Regidx 0)).run ready = .ok 0#64 ready := rfl
  have dest := jump_eq base 91 93 8#64 (by decide)
  have taken : (execute_BTYPE 8 (.Regidx 0) (.Regidx 5) .BEQ).run ready =
      .ok (.Retire_Success ()) (if value = 0#64 then put ready .nextPC (sitePC base 93) else ready) := by
    simp only [execute_BTYPE, run_bind, read, zero, show sign_extend (m := 64) (8 : BitVec 13) = 8#64 from rfl]
    by_cases h : value = 0#64
    · have frame := cursor.frame.put .nextPC (fallPC base 91) rfl
      have allowed := permit_jump ready _ (site_even entry 93) (entry.platform.profile ready frame.stable).1
      simp only [h, beq_self_eq_true, if_true, run_pure, run_read ready .PC _ current, run_bind]
      change (jump_to (sitePC base 91 + 8#64)).run ready = _
      rw [dest]
      exact allowed
    · simp [h, RETIRE_SUCCESS]
  by_cases h : value = 0#64
  · simp only [h, if_true]
    apply cursor.branch (j := 93) entry rfl
    change (execute_BTYPE 8 (.Regidx 0) (.Regidx 5) .BEQ).run ready = _
    rw [taken, if_pos h]
    exact congrArg (EStateM.Result.ok (ExecutionResult.Retire_Success ())) (put_replace _ _ _ _)
  · simp only [h, if_false]
    apply cursor.branch (j := 92) entry rfl
    change (execute_BTYPE 8 (.Regidx 0) (.Regidx 5) .BEQ).run ready = _
    rw [taken, if_neg h]
    change EStateM.Result.ok (ExecutionResult.Retire_Success ()) (put s .nextPC (fallPC base 91)) = _
    rw [fall_eq base 91 92 rfl]



theorem table_limit_compare {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 86 s)
    (count limit : Address) (hc : s.regs.get? .x22 = some count)
    (hl : s.regs.get? .x5 = some limit) :
    let next : Index := if limit.toNat ≤ count.toNat then 94 else 87
    let t := advance s (sitePC base next)
    BodyReplay base (returnPC initial) s [callerEvent base 86] t ∧ Cursor p initial base next t := by
  let ready := put s .nextPC (fallPC base 86)
  have current : ready.regs.get? .PC = some (sitePC base 86) := prepared_read _ (by decide) cursor.pc
  have hc' : ready.regs.get? .x22 = some count := prepared_read _ (by decide) hc
  have hl' : ready.regs.get? .x5 = some limit := prepared_read _ (by decide) hl
  have rc : (rX_bits (.Regidx 22)).run ready = .ok count ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x22 _ hc']
  have rl : (rX_bits (.Regidx 5)).run ready = .ok limit ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x5 _ hl']
  have order : zopz0zKzJ_u count limit = decide (limit.toNat ≤ count.toNat) := by
    apply Bool.eq_iff_iff.mpr
    simp [zopz0zKzJ_u, Sail.BitVec.toNatInt]
  have dest := jump_eq base 86 94 26#64 (by decide)
  have taken : (execute_BTYPE 26 (.Regidx 5) (.Regidx 22) .BGEU).run ready =
      .ok (.Retire_Success ()) (if limit.toNat ≤ count.toNat then put ready .nextPC (sitePC base 94) else ready) := by
    simp only [execute_BTYPE, run_bind, rc, rl, order, run_pure,
      show sign_extend (m := 64) (26 : BitVec 13) = 26#64 from rfl]
    by_cases h : limit.toNat ≤ count.toNat
    · have frame := cursor.frame.put .nextPC (fallPC base 86) rfl
      have allowed := permit_jump ready _ (site_even entry 94) (entry.platform.profile ready frame.stable).1
      simp only [h, decide_true, if_true, run_read ready .PC _ current, run_bind]
      change (jump_to (sitePC base 86 + 26#64)).run ready = _
      rw [dest]
      exact allowed
    · simp [h, RETIRE_SUCCESS]
  by_cases h : limit.toNat ≤ count.toNat
  · simp only [h, if_true]
    apply cursor.branch (j := 94) entry rfl
    change (execute_BTYPE 26 (.Regidx 5) (.Regidx 22) .BGEU).run ready = _
    rw [taken, if_pos h]
    exact congrArg (EStateM.Result.ok (ExecutionResult.Retire_Success ())) (put_replace _ _ _ _)
  · simp only [h, if_false]
    apply cursor.branch (j := 87) entry rfl
    change (execute_BTYPE 26 (.Regidx 5) (.Regidx 22) .BGEU).run ready = _
    rw [taken, if_neg h]
    change EStateM.Result.ok (ExecutionResult.Retire_Success ()) (put s .nextPC (fallPC base 86)) = _
    rw [fall_eq base 86 87 rfl]

theorem bucket_limit_compare {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 92 s)
    (count limit : Address) (hc : s.regs.get? .x23 = some count)
    (hl : s.regs.get? .x5 = some limit) :
    let next : Index := if limit.toNat ≤ count.toNat then 94 else 93
    let t := advance s (sitePC base next)
    BodyReplay base (returnPC initial) s [callerEvent base 92] t ∧ Cursor p initial base next t := by
  let ready := put s .nextPC (fallPC base 92)
  have current : ready.regs.get? .PC = some (sitePC base 92) := prepared_read _ (by decide) cursor.pc
  have hc' : ready.regs.get? .x23 = some count := prepared_read _ (by decide) hc
  have hl' : ready.regs.get? .x5 = some limit := prepared_read _ (by decide) hl
  have rc : (rX_bits (.Regidx 23)).run ready = .ok count ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x23 _ hc']
  have rl : (rX_bits (.Regidx 5)).run ready = .ok limit ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x5 _ hl']
  have order : zopz0zKzJ_u count limit = decide (limit.toNat ≤ count.toNat) := by
    apply Bool.eq_iff_iff.mpr
    simp [zopz0zKzJ_u, Sail.BitVec.toNatInt]
  have dest := jump_eq base 92 94 6#64 (by decide)
  have taken : (execute_BTYPE 6 (.Regidx 5) (.Regidx 23) .BGEU).run ready =
      .ok (.Retire_Success ()) (if limit.toNat ≤ count.toNat then put ready .nextPC (sitePC base 94) else ready) := by
    simp only [execute_BTYPE, run_bind, rc, rl, order, run_pure,
      show sign_extend (m := 64) (6 : BitVec 13) = 6#64 from rfl]
    by_cases h : limit.toNat ≤ count.toNat
    · have frame := cursor.frame.put .nextPC (fallPC base 92) rfl
      have allowed := permit_jump ready _ (site_even entry 94) (entry.platform.profile ready frame.stable).1
      simp only [h, decide_true, if_true, run_read ready .PC _ current, run_bind]
      change (jump_to (sitePC base 92 + 6#64)).run ready = _
      rw [dest]
      exact allowed
    · simp [h, RETIRE_SUCCESS]
  by_cases h : limit.toNat ≤ count.toNat
  · simp only [h, if_true]
    apply cursor.branch (j := 94) entry rfl
    change (execute_BTYPE 6 (.Regidx 5) (.Regidx 23) .BGEU).run ready = _
    rw [taken, if_pos h]
    exact congrArg (EStateM.Result.ok (ExecutionResult.Retire_Success ())) (put_replace _ _ _ _)
  · simp only [h, if_false]
    apply cursor.branch (j := 93) entry rfl
    change (execute_BTYPE 6 (.Regidx 5) (.Regidx 23) .BGEU).run ready = _
    rw [taken, if_neg h]
    change EStateM.Result.ok (ExecutionResult.Retire_Success ()) (put s .nextPC (fallPC base 92)) = _
    rw [fall_eq base 92 93 rfl]


theorem limit_result_default {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 80 s) :
    let t := advanceData s (sitePC base 81) .x10 0#64
    BodyReplay base (returnPC initial) s [callerEvent base 80] t ∧ Cursor p initial base 81 t :=
  cursor.written entry .x10 0#64 rfl (by decide) (by decide) rfl 0 rfl (by rfl)

end Discv5.IPFits.RISCV64
