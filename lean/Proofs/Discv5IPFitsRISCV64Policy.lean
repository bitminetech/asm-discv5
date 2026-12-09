import Proofs.Discv5IPFitsRISCV64Input

set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

namespace Discv5.IPFits.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view put_replace)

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

theorem policy_address {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 19 s)
    (state : s.regs.get? .x25 = some (stateBase p initial)) :
    ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧ Cursor p initial base 22 t ∧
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
  refine ⟨w, _, one.1.append (two.1.append three.1), three.2, written_value _ _ (by decide), ?_, ?_⟩
  · unfold w v u advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact state
  · intro r hpc hn h17
    unfold w v u advanceData
    repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h17]

theorem read_policy_first {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 22 s)
    (pointer : s.regs.get? .x17 = some (stateBase p initial + 0x808#64)) :
    let location := (policyLoan p initial).base + (0 : BitVec 12).signExtend 64
    let value := mappedBytes (view p initial) location 8
    let t := advanceData s (sitePC base 23) .x5 value
    BodyReplay base (returnPC initial) s [callerEvent base 22 location] t ∧
      Cursor p initial base 23 t := by
  let address := (policyLoan p initial).base
  let location := address + (0 : BitVec 12).signExtend 64
  let value := mappedBytes (view p initial) location 8
  let ready := put s .nextPC (sitePC base 23)
  have h : ready.regs.get? .x17 = some address :=
    prepared_read _ (by decide) pointer
  have read : (rX_bits (.Regidx 17)).run ready = .ok address ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x17 _ h]
  have frame := cursor.frame.put .nextPC (sitePC base 23) rfl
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
  have observed : effectiveAddress s (siteAt 22) = location := by
    change ((s.regs.get? .x17).getD 0) + 0#64 = location
    rw [pointer]
    rfl
  exact cursor.written entry .x5 value rfl (by decide) (by decide) rfl _ observed effect

theorem policy_second_address {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 23 s)
    (state : s.regs.get? .x25 = some (stateBase p initial)) :
    ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧ Cursor p initial base 26 t ∧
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
  refine ⟨w, _, one.1.append (two.1.append three.1), three.2, written_value _ _ (by decide), ?_, ?_⟩
  · unfold w v u advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
  · intro r hpc hn h17
    unfold w v u advanceData
    repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h17]

theorem policy_lan_address {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 29 s)
    (state : s.regs.get? .x25 = some (stateBase p initial)) :
    ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧ Cursor p initial base 32 t ∧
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
  refine ⟨w, _, one.1.append (two.1.append three.1), three.2, written_value _ _ (by decide), ?_, ?_⟩
  · unfold w v u advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
  · intro r hpc hn h17
    unfold w v u advanceData
    repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h17]

theorem read_policy_second {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 26 s)
    (pointer : s.regs.get? .x17 = some (stateBase p initial + 0x810#64)) :
    let location := (stateBase p initial + 0x810#64) + (0 : BitVec 12).signExtend 64
    let value := mappedBytes (view p initial) location 8
    let t := advanceData s (sitePC base 27) .x6 value
    BodyReplay base (returnPC initial) s [callerEvent base 26 location] t ∧
      Cursor p initial base 27 t := by
  let address := stateBase p initial + 0x810#64
  let location := address + (0 : BitVec 12).signExtend 64
  let value := mappedBytes (view p initial) location 8
  let ready := put s .nextPC (sitePC base 27)
  have h : ready.regs.get? .x17 = some address := prepared_read _ (by decide) pointer
  have read : (rX_bits (.Regidx 17)).run ready = .ok address ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x17 _ h]
  have frame := cursor.frame.put .nextPC (sitePC base 27) rfl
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
  have effect := execute_input_load 0 (.Regidx 17) (.Regidx 6) value grant (by rfl)
  have observed : effectiveAddress s (siteAt 26) = location := by
    change ((s.regs.get? .x17).getD 0) + 0#64 = location
    rw [pointer]
    rfl
  exact cursor.written entry .x6 value rfl (by decide) (by decide) rfl _ observed effect

theorem read_policy_lan {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 32 s)
    (pointer : s.regs.get? .x17 = some (stateBase p initial + 0x828#64)) :
    let location := (stateBase p initial + 0x828#64) + (0 : BitVec 12).signExtend 64
    let value := mappedBytes (view p initial) location 8
    let t := advanceData s (sitePC base 33) .x5 value
    BodyReplay base (returnPC initial) s [callerEvent base 32 location] t ∧
      Cursor p initial base 33 t := by
  let address := stateBase p initial + 0x828#64
  let location := address + (0 : BitVec 12).signExtend 64
  let value := mappedBytes (view p initial) location 8
  let ready := put s .nextPC (sitePC base 33)
  have h : ready.regs.get? .x17 = some address := prepared_read _ (by decide) pointer
  have read : (rX_bits (.Regidx 17)).run ready = .ok address ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x17 _ h]
  have frame := cursor.frame.put .nextPC (sitePC base 33) rfl
  have address_eq : address = (policyLoan p initial).base + BitVec.ofNat 64 32 := by
    change stateBase p initial + 0x828#64 = (stateBase p initial + 0x808#64) + 32#64
    rw [BitVec.add_assoc]
    rfl
  have location_eq : address + (0 : BitVec 12).signExtend 64 =
      (policyLoan p initial).base + BitVec.ofNat 64 32 :=
    (BitVec.add_zero address).trans address_eq
  have span : ∀ i < 8, InputData p initial (address + (0 : BitVec 12).signExtend 64 + BitVec.ofNat 64 i) := by
    intro i hi
    exact .inr (.inr (.inl (location_eq.symm ▸ policy_span entry 32 (by decide) i hi)))
  have aligned : (address + (0 : BitVec 12).signExtend 64).toNat % 8 = 0 :=
    location_eq.symm ▸ policy_aligned entry 32 (by decide) (by decide)
  have grant := load_input_word entry frame (.Regidx 17) address ((0 : BitVec 12).signExtend 64)
    read span aligned
  have same : mappedBytes (view p ready) location 8 = mappedBytes (view p initial) location 8 := by
    apply mapped_congr
    intro i hi
    exact input_unchanged entry frame (span i hi)
  rw [same] at grant
  have effect := execute_input_load 0 (.Regidx 17) (.Regidx 5) value grant (by rfl)
  have observed : effectiveAddress s (siteAt 32) = location := by
    change ((s.regs.get? .x17).getD 0) + 0#64 = location
    rw [pointer]
    rfl
  exact cursor.written entry .x5 value rfl (by decide) (by decide) rfl _ observed effect

theorem combine_limits {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 27 s) (a b : Address)
    (first : s.regs.get? .x5 = some a) (second : s.regs.get? .x6 = some b) :
    let t := advanceData s (sitePC base 28) .x5 (a ||| b)
    BodyReplay base (returnPC initial) s [callerEvent base 27] t ∧ Cursor p initial base 28 t := by
  apply cursor.written entry .x5 (a ||| b) rfl (by decide) (by decide) rfl 0 rfl
  let ready := put s .nextPC (sitePC base 28)
  have r5 : ready.regs.get? .x5 = some a := prepared_read _ (by decide) first
  have r6 : ready.regs.get? .x6 = some b := prepared_read _ (by decide) second
  have ra : (rX_bits (.Regidx 5)).run ready = .ok a ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x5 _ r5]
  have rb : (rX_bits (.Regidx 6)).run ready = .ok b ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x6 _ r6]
  change (execute_RTYPE (.Regidx 6) (.Regidx 5) (.Regidx 5) .OR).run ready = _
  simp only [execute_RTYPE, run_bind, run_pure, ra, rb]
  rfl

theorem policy_gate {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 28 s) (value : Address)
    (known : s.regs.get? .x5 = some value) :
    let next : Index := if value = 0#64 then 93 else 29
    let t := advance s (sitePC base next)
    BodyReplay base (returnPC initial) s [callerEvent base 28] t ∧ Cursor p initial base next t := by
  let ready := put s .nextPC (fallPC base 28)
  have current : ready.regs.get? .PC = some (sitePC base 28) :=
    prepared_read _ (by decide) cursor.pc
  have known' : ready.regs.get? .x5 = some value := prepared_read _ (by decide) known
  have read : (rX_bits (.Regidx 5)).run ready = .ok value ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x5 _ known']
  have zero : (rX_bits (.Regidx 0)).run ready = .ok 0#64 ready := rfl
  have dest := jump_eq base 28 93 210#64 (by decide)
  have taken : (execute_BTYPE 210 (.Regidx 0) (.Regidx 5) .BEQ).run ready =
      .ok (.Retire_Success ()) (if value = 0#64 then put ready .nextPC (sitePC base 93) else ready) := by
    simp only [execute_BTYPE, run_bind, read, zero, show sign_extend (m := 64) (210 : BitVec 13) = 210#64 from rfl]
    by_cases h : value = 0#64
    · have frame := cursor.frame.put .nextPC (fallPC base 28) rfl
      have allowed := permit_jump ready _ (site_even entry 93) (entry.platform.profile ready frame.stable).1
      simp only [h, beq_self_eq_true, if_true, run_pure, run_read ready .PC _ current, run_bind]
      change (jump_to (sitePC base 28 + 210#64)).run ready = _
      rw [dest]
      exact allowed
    · simp [h, RETIRE_SUCCESS]
  by_cases h : value = 0#64
  · simp only [h, if_true]
    apply cursor.branch (j := 93) entry rfl
    change (execute_BTYPE 210 (.Regidx 0) (.Regidx 5) .BEQ).run ready = _
    rw [taken, if_pos h]
    exact congrArg (EStateM.Result.ok (ExecutionResult.Retire_Success ())) (put_replace _ _ _ _)
  · simp only [h, if_false]
    apply cursor.branch (j := 29) entry rfl
    change (execute_BTYPE 210 (.Regidx 0) (.Regidx 5) .BEQ).run ready = _
    rw [taken, if_neg h]
    change EStateM.Result.ok (ExecutionResult.Retire_Success ()) (put s .nextPC (fallPC base 28)) = _
    rw [fall_eq base 28 29 rfl]

theorem lan_policy_gate {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 33 s) (value : Address)
    (known : s.regs.get? .x5 = some value) :
    let next : Index := if value = 0#64 then 34 else 37
    let t := advance s (sitePC base next)
    BodyReplay base (returnPC initial) s [callerEvent base 33] t ∧ Cursor p initial base next t := by
  let ready := put s .nextPC (fallPC base 33)
  have current : ready.regs.get? .PC = some (sitePC base 33) := prepared_read _ (by decide) cursor.pc
  have known' : ready.regs.get? .x5 = some value := prepared_read _ (by decide) known
  have read : (rX_bits (.Regidx 5)).run ready = .ok value ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x5 _ known']
  have zero : (rX_bits (.Regidx 0)).run ready = .ok 0#64 ready := rfl
  have dest := jump_eq base 33 37 12#64 (by decide)
  have taken : (execute_BTYPE 12 (.Regidx 0) (.Regidx 5) .BNE).run ready =
      .ok (.Retire_Success ()) (if value = 0#64 then ready else put ready .nextPC (sitePC base 37)) := by
    simp only [execute_BTYPE, run_bind, read, zero, show sign_extend (m := 64) (12 : BitVec 13) = 12#64 from rfl]
    by_cases h : value = 0#64
    · simp [h, RETIRE_SUCCESS]
    · have frame := cursor.frame.put .nextPC (fallPC base 33) rfl
      have allowed := permit_jump ready _ (site_even entry 37) (entry.platform.profile ready frame.stable).1
      have ne : (value != 0#64) = true := by simpa using h
      simp only [h, ne, if_true, if_false, run_pure, run_read ready .PC _ current, run_bind]
      change (jump_to (sitePC base 33 + 12#64)).run ready = _
      rw [dest]
      exact allowed
  by_cases h : value = 0#64
  · simp only [h, if_true]
    apply cursor.branch (j := 34) entry rfl
    change (execute_BTYPE 12 (.Regidx 0) (.Regidx 5) .BNE).run ready = _
    rw [taken, if_pos h]
    change EStateM.Result.ok (ExecutionResult.Retire_Success ()) (put s .nextPC (fallPC base 33)) = _
    rw [fall_eq base 33 34 rfl]
  · simp only [h, if_false]
    apply cursor.branch (j := 37) entry rfl
    change (execute_BTYPE 12 (.Regidx 0) (.Regidx 5) .BNE).run ready = _
    rw [taken, if_neg h]
    exact congrArg (EStateM.Result.ok (ExecutionResult.Retire_Success ())) (put_replace _ _ _ _)

theorem candidate_argument {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 34 s)
    (candidate : s.regs.get? .x9 = some (candidateBase initial)) :
    let t := advanceData s (sitePC base 35) .x10 (candidateBase initial)
    BodyReplay base (returnPC initial) s [callerEvent base 34] t ∧ Cursor p initial base 35 t := by
  apply cursor.written entry .x10 (candidateBase initial) rfl (by decide) (by decide) rfl 0 rfl
  let ready := put s .nextPC (sitePC base 35)
  have h : ready.regs.get? .x9 = some (candidateBase initial) := prepared_read _ (by decide) candidate
  have read : (rX_bits (.Regidx 9)).run ready = .ok (candidateBase initial) ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x9 _ h]
  change (execute_RTYPE (.Regidx 9) (.Regidx 0) (.Regidx 10) .ADD).run ready = _
  simp only [execute_RTYPE, run_bind, run_pure, read,
    show (rX_bits (.Regidx 0)).run ready = .ok 0#64 ready from rfl, BitVec.zero_add]
  rfl

theorem disabled_exit {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 93 s) :
    ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧ Frame p initial t ∧
      t.regs.get? .PC = some (returnPC initial) ∧ t.regs.get? .x10 = some 1#64 ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr t i = Discv5.Bucket.RISCV64.savedGpr initial i) := by
  let u := advanceData s (sitePC base 94) .x10 1#64
  have first : BodyReplay base (returnPC initial) s [callerEvent base 93] u ∧ Cursor p initial base 94 u :=
    cursor.written (j := 94) entry .x10 1#64 rfl (by decide) (by decide) rfl 0 rfl (by rfl)
  have pc : u.regs.get? .PC = some (base + 280#64) := first.2.pc
  obtain ⟨t, rest, frame, pc', result, sp, saved⟩ := exit_fits entry first.2.frame pc first.2.stackReg first.2.spills
  refine ⟨t, _, first.1.append rest, frame, pc', ?_, sp, saved⟩
  exact result.trans (written_value _ _ (by decide))

theorem disabled_policy_path {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 19 s)
    (state : s.regs.get? .x25 = some (stateBase p initial))
    (limitsZero :
      mappedBytes (view p initial) ((policyLoan p initial).base + (0 : BitVec 12).signExtend 64) 8 |||
      mappedBytes (view p initial) ((stateBase p initial + 0x810#64) + (0 : BitVec 12).signExtend 64) 8 = 0#64) :
    ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧ Frame p initial t ∧
      t.regs.get? .PC = some (returnPC initial) ∧ t.regs.get? .x10 = some 1#64 ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr t i = Discv5.Bucket.RISCV64.savedGpr initial i) := by
  let a := mappedBytes (view p initial) ((policyLoan p initial).base + (0 : BitVec 12).signExtend 64) 8
  let b := mappedBytes (view p initial) ((stateBase p initial + 0x810#64) + (0 : BitVec 12).signExtend 64) 8
  obtain ⟨u, tu, runU, curU, ptrU, stateU, _⟩ := policy_address entry cursor state
  let v := advanceData u (sitePC base 23) .x5 a
  have stepV : BodyReplay base (returnPC initial) u [callerEvent base 22 ((policyLoan p initial).base + (0 : BitVec 12).signExtend 64)] v ∧ Cursor p initial base 23 v :=
    read_policy_first entry curU ptrU
  have stateV : v.regs.get? .x25 = some (stateBase p initial) :=
    written_read _ _ (by decide) (by decide) (by decide) stateU
  have firstV : v.regs.get? .x5 = some a := written_value _ _ (by decide)
  obtain ⟨w, tw, runW, curW, ptrW, firstW, _⟩ := policy_second_address entry stepV.2 stateV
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
  obtain ⟨t, tz, runZ, frame, pc, result, sp, saved⟩ := disabled_exit entry gate.2
  exact ⟨t, _, runU.append (stepV.1.append (runW.append (stepX.1.append (stepY.1.append (gate.1.append runZ))))),
    frame, pc, result, sp, saved⟩

theorem disabled_run {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base)
    (limitsZero :
      mappedBytes (view p s) ((policyLoan p s).base + (0 : BitVec 12).signExtend 64) 8 |||
      mappedBytes (view p s) ((stateBase p s + 0x810#64) + (0 : BitVec 12).signExtend 64) 8 = 0#64) :
    ∃ t trace, BodyReplay base (returnPC s) s trace t ∧ Frame p s t ∧
      t.regs.get? .PC = some (returnPC s) ∧ t.regs.get? .x10 = some 1#64 ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr t i = Discv5.Bucket.RISCV64.savedGpr s i) := by
  obtain ⟨u, tu, runU, curU, context, _, _, _⟩ := save_arguments entry
  let v := advanceData u (sitePC base 19) .x25 (stateBase p s)
  have stepV := read_context entry curU context
  have state : v.regs.get? .x25 = some (stateBase p s) := written_value _ _ (by decide)
  obtain ⟨t, trace, rest, frame, pc, result, sp, saved⟩ := disabled_policy_path entry stepV.2 state limitsZero
  exact ⟨t, _, (entry_path entry).append (runU.append (stepV.1.append rest)), frame, pc, result, sp, saved⟩

end Discv5.IPFits.RISCV64
