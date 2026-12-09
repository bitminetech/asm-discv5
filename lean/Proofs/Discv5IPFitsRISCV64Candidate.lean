import Proofs.Discv5IPFitsRISCV64Invoke

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

namespace Discv5.IPFits.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

theorem candidate_loan_valid {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (candidateLoan s).Valid := by
  change (candidateBase s + 8#64).toNat + 24 ≤ 2^64
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 8 < 2^64),
    Nat.mod_eq_of_lt (by have h := entry.candidateValid; omega)]
  have h := entry.candidateValid
  omega

theorem candidate_family_span {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    Span (candidateLoan s) (candidateBase s + 8#64) 8 := by
  have span := address_span (candidate_loan_valid entry) (off := 0) (width := 8) (by change 0 + 8 ≤ 24; decide)
  simpa only [BitVec.add_zero] using span

theorem candidate_family_aligned {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (candidateBase s + 8#64).toNat % 8 = 0 := by
  have nat : (candidateBase s + 8#64).toNat = (candidateBase s).toNat + 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 8 < 2^64),
      Nat.mod_eq_of_lt (by have h := entry.candidateValid; omega)]
  rw [nat]
  have h := entry.candidateAligned
  omega

theorem read_candidate_family {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 37 s)
    (pointer : s.regs.get? .x9 = some (candidateBase initial)) :
    let location := candidateBase initial + (8 : BitVec 12).signExtend 64
    let value := mappedBytes (view p initial) location 8
    let t := advanceData s (sitePC base 38) .x5 value
    BodyReplay base (returnPC initial) s [callerEvent base 37 location] t ∧ Cursor p initial base 38 t := by
  let address := candidateBase initial
  let location := address + (8 : BitVec 12).signExtend 64
  let value := mappedBytes (view p initial) location 8
  let ready := put s .nextPC (sitePC base 38)
  have h : ready.regs.get? .x9 = some address := prepared_read _ (by decide) pointer
  have read : (rX_bits (.Regidx 9)).run ready = .ok address ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x9 _ h]
  have frame := cursor.frame.put .nextPC (sitePC base 38) rfl
  have span : ∀ i < 8, InputData p initial (address + (8 : BitVec 12).signExtend 64 + BitVec.ofNat 64 i) := by
    intro i hi
    exact .inr (.inl (candidate_family_span entry i hi))
  have grant := load_input_word entry frame (.Regidx 9) address ((8 : BitVec 12).signExtend 64)
    read span (candidate_family_aligned entry)
  have same : mappedBytes (view p ready) location 8 = mappedBytes (view p initial) location 8 := by
    apply mapped_congr
    intro i hi
    exact input_unchanged entry frame (span i hi)
  rw [same] at grant
  have effect := execute_input_load 8 (.Regidx 9) (.Regidx 5) value grant (by rfl)
  have observed : effectiveAddress s (siteAt 37) = location := by
    change ((s.regs.get? .x9).getD 0) + 8#64 = location
    rw [pointer]
    rfl
  exact cursor.written entry .x5 value rfl (by decide) (by decide) rfl _ observed effect

theorem policy_prefix4_address {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 38 s)
    (state : s.regs.get? .x25 = some (stateBase p initial)) :
    ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧ Cursor p initial base 41 t ∧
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
  refine ⟨w, _, one.1.append (two.1.append three.1), three.2, written_value _ _ (by decide), ?_, ?_⟩
  · unfold w v u advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
  · intro r hpc hn h17
    unfold w v u advanceData
    repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h17]


theorem read_policy_prefix4 {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 41 s)
    (pointer : s.regs.get? .x17 = some (stateBase p initial + 0x818#64)) :
    let location := (stateBase p initial + 0x818#64) + (0 : BitVec 12).signExtend 64
    let value := mappedBytes (view p initial) location 8
    let t := advanceData s (sitePC base 42) .x24 value
    BodyReplay base (returnPC initial) s [callerEvent base 41 location] t ∧
      Cursor p initial base 42 t := by
  let address := stateBase p initial + 0x818#64
  let location := address + (0 : BitVec 12).signExtend 64
  let value := mappedBytes (view p initial) location 8
  let ready := put s .nextPC (sitePC base 42)
  have h : ready.regs.get? .x17 = some address := prepared_read _ (by decide) pointer
  have read : (rX_bits (.Regidx 17)).run ready = .ok address ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x17 _ h]
  have frame := cursor.frame.put .nextPC (sitePC base 42) rfl
  have address_eq : address = (policyLoan p initial).base + BitVec.ofNat 64 16 := by
    change stateBase p initial + 0x818#64 = (stateBase p initial + 0x808#64) + 16#64
    rw [BitVec.add_assoc]
    rfl
  have location_eq : address + (0 : BitVec 12).signExtend 64 =
      (policyLoan p initial).base + BitVec.ofNat 64 16 :=
    (BitVec.add_zero address).trans address_eq
  have span : ∀ i < 8, InputData p initial (address + (0 : BitVec 12).signExtend 64 + BitVec.ofNat 64 i) := by
    intro i hi
    exact .inr (.inr (.inl (location_eq.symm ▸ policy_span entry 16 (by decide) i hi)))
  have aligned : (address + (0 : BitVec 12).signExtend 64).toNat % 8 = 0 :=
    location_eq.symm ▸ policy_aligned entry 16 (by decide) (by decide)
  have grant := load_input_word entry frame (.Regidx 17) address ((0 : BitVec 12).signExtend 64)
    read span aligned
  have same : mappedBytes (view p ready) location 8 = mappedBytes (view p initial) location 8 := by
    apply mapped_congr
    intro i hi
    exact input_unchanged entry frame (span i hi)
  rw [same] at grant
  have effect := execute_input_load 0 (.Regidx 17) (.Regidx 24) value grant (by rfl)
  have observed : effectiveAddress s (siteAt 41) = location := by
    change ((s.regs.get? .x17).getD 0) + 0#64 = location
    rw [pointer]
    rfl
  exact cursor.written entry .x24 value rfl (by decide) (by decide) rfl _ observed effect


theorem policy_prefix6_address {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 44 s)
    (state : s.regs.get? .x25 = some (stateBase p initial)) :
    ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧ Cursor p initial base 47 t ∧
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
  refine ⟨w, _, one.1.append (two.1.append three.1), three.2, written_value _ _ (by decide), ?_, ?_⟩
  · unfold w v u advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
  · intro r hpc hn h17
    unfold w v u advanceData
    repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h17]


theorem read_policy_prefix6 {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 47 s)
    (pointer : s.regs.get? .x17 = some (stateBase p initial + 0x820#64)) :
    let location := (stateBase p initial + 0x820#64) + (0 : BitVec 12).signExtend 64
    let value := mappedBytes (view p initial) location 8
    let t := advanceData s (sitePC base 48) .x24 value
    BodyReplay base (returnPC initial) s [callerEvent base 47 location] t ∧
      Cursor p initial base 48 t := by
  let address := stateBase p initial + 0x820#64
  let location := address + (0 : BitVec 12).signExtend 64
  let value := mappedBytes (view p initial) location 8
  let ready := put s .nextPC (sitePC base 48)
  have h : ready.regs.get? .x17 = some address := prepared_read _ (by decide) pointer
  have read : (rX_bits (.Regidx 17)).run ready = .ok address ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x17 _ h]
  have frame := cursor.frame.put .nextPC (sitePC base 48) rfl
  have address_eq : address = (policyLoan p initial).base + BitVec.ofNat 64 24 := by
    change stateBase p initial + 0x820#64 = (stateBase p initial + 0x808#64) + 24#64
    rw [BitVec.add_assoc]
    rfl
  have location_eq : address + (0 : BitVec 12).signExtend 64 =
      (policyLoan p initial).base + BitVec.ofNat 64 24 :=
    (BitVec.add_zero address).trans address_eq
  have span : ∀ i < 8, InputData p initial (address + (0 : BitVec 12).signExtend 64 + BitVec.ofNat 64 i) := by
    intro i hi
    exact .inr (.inr (.inl (location_eq.symm ▸ policy_span entry 24 (by decide) i hi)))
  have aligned : (address + (0 : BitVec 12).signExtend 64).toNat % 8 = 0 :=
    location_eq.symm ▸ policy_aligned entry 24 (by decide) (by decide)
  have grant := load_input_word entry frame (.Regidx 17) address ((0 : BitVec 12).signExtend 64)
    read span aligned
  have same : mappedBytes (view p ready) location 8 = mappedBytes (view p initial) location 8 := by
    apply mapped_congr
    intro i hi
    exact input_unchanged entry frame (span i hi)
  rw [same] at grant
  have effect := execute_input_load 0 (.Regidx 17) (.Regidx 24) value grant (by rfl)
  have observed : effectiveAddress s (siteAt 47) = location := by
    change ((s.regs.get? .x17).getD 0) + 0#64 = location
    rw [pointer]
    rfl
  exact cursor.written entry .x24 value rfl (by decide) (by decide) rfl _ observed effect



end Discv5.IPFits.RISCV64
