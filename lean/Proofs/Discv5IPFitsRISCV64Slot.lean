import Proofs.Discv5IPFitsRISCV64ScanStart

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

namespace Discv5.IPFits.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view put_replace jump_link)

theorem table_valid {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (tableLoan p s).Valid := by
  change (stateBase p s + 0x830#64).toNat + slots * stride ≤ 2^64
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 0x830 < 2^64),
    Nat.mod_eq_of_lt (by have h := entry.tableValid; unfold slots stride at h; omega)]
  exact entry.tableValid

theorem slot_span {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (i off width : Nat) (within : i < slots) (fit : off + width ≤ stride) :
    Span (tableLoan p s) (slotBase p s i + BitVec.ofNat 64 off) width := by
  have size : i * stride + off + width ≤ slots * stride := by
    unfold slots stride at *
    omega
  have span := address_span (table_valid entry) (off := i * stride + off) (width := width) size
  simpa only [slotBase, tableBase, tableLoan, BitVec.add_assoc, BitVec.ofNat_add] using span

theorem slot_input {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (i off width : Nat) (within : i < slots) (fit : off + width ≤ stride) :
    ∀ j < width, InputData p s (slotBase p s i + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  intro j hj
  exact .inr (.inr (.inr (slot_span entry i off width within fit j hj)))

theorem load_input_byte {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (frame : Frame p initial s) (src : regidx) (pointer off : Address)
    (reg : (rX_bits src).run s = .ok pointer s) (loan : InputData p initial (pointer + off)) :
    (vmem_read src off 1 (.Load .Data) false false false).run s =
      .ok (.Ok ((view p s).byteAt (pointer + off))) s := by
  have addr : (get_transformed_data_addr src off (.Load .Data) 1).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr (pointer + off))) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, reg,
      entry.platform.readAddress s frame.stable _ (.inl loan)]
  obtain ⟨status, mode, atStatus, mprv, translation⟩ := entry.platform.dataProfile s frame.stable
  have user := (frame.stable.1.registers .cur_privilege rfl).trans entry.platform.user
  have span : ∀ i < 1, InputData p initial (pointer + off + BitVec.ofNat 64 i) := by
    intro i hi
    have : i = 0 := by omega
    subst i
    simpa using loan
  have ram := (entry.platform.inputRam s frame.stable _ 1 (.inl rfl) (Nat.mod_one _) span).ordinary
  have value := byte_vmem_from_RAM status mode atStatus mprv user translation ram
  simp only [EStateM.run] at addr value
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, addr, value]

theorem execute_input_byte {s t : Machine} (imm : BitVec 12) (src dst : regidx) (value : BitVec 8)
    (grant : (vmem_read src (imm.signExtend 64) 1 (.Load .Data) false false false).run s =
      .ok (.Ok value) s) (written : (wX_bits dst (value.zeroExtend 64)).run s = .ok () t) :
    (executeScalar (.LOAD (imm, src, dst, true, 1))).run s = .ok (.Retire_Success ()) t := by
  have checkWidth : ((LeanRV64D.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [executeScalar, Discv5.Bucket.RISCV64.executeScalar, Discv5.LogDistance.RISCV64.executeScalar,
    execute_LOAD, run_bind, show sign_extend (m := 64) imm = imm.signExtend 64 from rfl]
  erw [checkWidth]
  dsimp only
  erw [grant]
  dsimp only
  simp only [run_bind, RETIRE_SUCCESS]
  erw [show extend_value true value = value.zeroExtend 64 from rfl, written]
  rfl

theorem read_slot_active {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 54 s) (i : Nat) (within : i < slots)
    (pointer : s.regs.get? .x20 = some (slotBase p initial i)) :
    let location := slotBase p initial i + (104 : BitVec 12).signExtend 64
    let value := (view p initial).byteAt location
    let t := advanceData s (sitePC base 55) .x5 (value.zeroExtend 64)
    BodyReplay base (returnPC initial) s [callerEvent base 54 location] t ∧ Cursor p initial base 55 t := by
  let origin := slotBase p initial i
  let location := origin + (104 : BitVec 12).signExtend 64
  let value := (view p initial).byteAt location
  let ready := put s .nextPC (sitePC base 55)
  have reg : ready.regs.get? .x20 = some origin := prepared_read _ (by decide) pointer
  have read : (rX_bits (.Regidx 20)).run ready = .ok origin ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x20 _ reg]
  have frame := cursor.frame.put .nextPC (sitePC base 55) rfl
  have loan : InputData p initial location := by
    have valid := slot_input entry i 104 1 within (by decide) 0 (by decide)
    simpa only [BitVec.add_zero] using valid
  have grant := load_input_byte entry frame (.Regidx 20) origin ((104 : BitVec 12).signExtend 64) read loan
  have same := input_unchanged entry frame loan
  rw [same] at grant
  have effect := execute_input_byte 104 (.Regidx 20) (.Regidx 5) value grant (by rfl)
  have observed : effectiveAddress s (siteAt 54) = location := by
    change ((s.regs.get? .x20).getD 0) + 104#64 = location
    rw [pointer]
    rfl
  exact cursor.written entry .x5 (value.zeroExtend 64) rfl (by decide) (by decide) rfl _ observed effect

theorem slot_active_gate {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 55 s) (value : Address)
    (known : s.regs.get? .x5 = some value) :
    let next : Index := if value = 0#64 then 77 else 56
    let t := advance s (sitePC base next)
    BodyReplay base (returnPC initial) s [callerEvent base 55] t ∧ Cursor p initial base next t := by
  let ready := put s .nextPC (fallPC base 55)
  have current : ready.regs.get? .PC = some (sitePC base 55) :=
    prepared_read _ (by decide) cursor.pc
  have known' : ready.regs.get? .x5 = some value := prepared_read _ (by decide) known
  have read : (rX_bits (.Regidx 5)).run ready = .ok value ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x5 _ known']
  have zero : (rX_bits (.Regidx 0)).run ready = .ok 0#64 ready := rfl
  have dest := jump_eq base 55 77 74#64 (by decide)
  have taken : (execute_BTYPE 74 (.Regidx 0) (.Regidx 5) .BEQ).run ready =
      .ok (.Retire_Success ()) (if value = 0#64 then put ready .nextPC (sitePC base 77) else ready) := by
    simp only [execute_BTYPE, run_bind, read, zero, show sign_extend (m := 64) (74 : BitVec 13) = 74#64 from rfl]
    by_cases h : value = 0#64
    · have frame := cursor.frame.put .nextPC (fallPC base 55) rfl
      have allowed := permit_jump ready _ (site_even entry 77) (entry.platform.profile ready frame.stable).1
      simp only [h, beq_self_eq_true, if_true, run_pure, run_read ready .PC _ current, run_bind]
      change (jump_to (sitePC base 55 + 74#64)).run ready = _
      rw [dest]
      exact allowed
    · simp [h, RETIRE_SUCCESS]
  by_cases h : value = 0#64
  · simp only [h, if_true]
    apply cursor.branch (j := 77) entry rfl
    change (execute_BTYPE 74 (.Regidx 0) (.Regidx 5) .BEQ).run ready = _
    rw [taken, if_pos h]
    exact congrArg (EStateM.Result.ok (ExecutionResult.Retire_Success ())) (put_replace _ _ _ _)
  · simp only [h, if_false]
    apply cursor.branch (j := 56) entry rfl
    change (execute_BTYPE 74 (.Regidx 0) (.Regidx 5) .BEQ).run ready = _
    rw [taken, if_neg h]
    change EStateM.Result.ok (ExecutionResult.Retire_Success ()) (put s .nextPC (fallPC base 55)) = _
    rw [fall_eq base 55 56 rfl]


theorem scan_advance {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 77 s)
    (pointer count : Address) (hp : s.regs.get? .x20 = some pointer)
    (hc : s.regs.get? .x21 = some count) :
    ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧ Cursor p initial base 79 t ∧
      t.regs.get? .x20 = some (pointer + 448#64) ∧
      t.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x20 → r ≠ .x21 → t.regs.get? r = s.regs.get? r := by
  let u := advanceData s (sitePC base 78) .x20 (pointer + 448#64)
  have one : BodyReplay base (returnPC initial) s [callerEvent base 77] u ∧ Cursor p initial base 78 u :=
    cursor.written (j := 78) entry .x20 (pointer + 448#64) rfl (by decide) (by decide) rfl 0 rfl (by
      let ready := put s .nextPC (sitePC base 78)
      have known : ready.regs.get? .x20 = some pointer := prepared_read _ (by decide) hp
      have rd : (rX_bits (.Regidx 20)).run ready = .ok pointer ready := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x20 _ known]
      exact add_immediate 448 (.Regidx 20) (.Regidx 20) pointer rd rfl)
  let v := advanceData u (sitePC base 79) .x21 (count + (-1 : BitVec 12).signExtend 64)
  have two : BodyReplay base (returnPC initial) u [callerEvent base 78] v ∧ Cursor p initial base 79 v :=
    one.2.written (j := 79) entry .x21 (count + (-1 : BitVec 12).signExtend 64) rfl (by decide) (by decide) rfl 0 rfl (by
      let ready := put u .nextPC (sitePC base 79)
      have known : ready.regs.get? .x21 = some count := by
        unfold ready u advanceData
        repeat rw [read_put_other _ _ _ _ (by decide)]
        exact hc
      have rd : (rX_bits (.Regidx 21)).run ready = .ok count ready := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x21 _ known]
      exact add_immediate (-1) (.Regidx 21) (.Regidx 21) count rd rfl)
  refine ⟨v, _, one.1.append two.1, two.2, ?_, ?_, ?_⟩
  · unfold v
    rw [written_read _ _ (by decide) (by decide) (by decide)]
    exact written_value _ _ (by decide)
  · exact written_value _ _ (by decide)
  · intro r hp hn h20 h21
    unfold v u advanceData
    repeat first | rw [read_put_other _ _ _ _ hp] | rw [read_put_other _ _ _ _ hn] |
      rw [read_put_other _ _ _ _ h20] | rw [read_put_other _ _ _ _ h21]

theorem scan_repeat_gate {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 79 s) (value : Address)
    (known : s.regs.get? .x21 = some value) :
    let next : Index := if value = 0#64 then 80 else 54
    let t := advance s (sitePC base next)
    BodyReplay base (returnPC initial) s [callerEvent base 79] t ∧ Cursor p initial base next t := by
  let ready := put s .nextPC (fallPC base 79)
  have current : ready.regs.get? .PC = some (sitePC base 79) := prepared_read _ (by decide) cursor.pc
  have known' : ready.regs.get? .x21 = some value := prepared_read _ (by decide) known
  have read : (rX_bits (.Regidx 21)).run ready = .ok value ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x21 _ known']
  have zero : (rX_bits (.Regidx 0)).run ready = .ok 0#64 ready := rfl
  have dest := jump_eq base 79 54 (-84 : BitVec 64) (by decide)
  have taken : (execute_BTYPE (-84) (.Regidx 0) (.Regidx 21) .BNE).run ready =
      .ok (.Retire_Success ()) (if value = 0#64 then ready else put ready .nextPC (sitePC base 54)) := by
    simp only [execute_BTYPE, run_bind, read, zero, show sign_extend (m := 64) (-84 : BitVec 13) = (-84 : BitVec 64) from rfl]
    by_cases h : value = 0#64
    · simp [h, RETIRE_SUCCESS]
    · have frame := cursor.frame.put .nextPC (fallPC base 79) rfl
      have allowed := permit_jump ready _ (site_even entry 54) (entry.platform.profile ready frame.stable).1
      have ne : (value != 0#64) = true := by simpa using h
      simp only [h, ne, if_true, if_false, run_pure, run_read ready .PC _ current, run_bind]
      change (jump_to (sitePC base 79 + (-84 : BitVec 64))).run ready = _
      rw [dest]
      exact allowed
  by_cases h : value = 0#64
  · simp only [h, if_true]
    apply cursor.branch (j := 80) entry rfl
    change (execute_BTYPE (-84) (.Regidx 0) (.Regidx 21) .BNE).run ready = _
    rw [taken, if_pos h]
    change EStateM.Result.ok (ExecutionResult.Retire_Success ()) (put s .nextPC (fallPC base 79)) = _
    rw [fall_eq base 79 80 rfl]
  · simp only [h, if_false]
    apply cursor.branch (j := 54) entry rfl
    change (execute_BTYPE (-84) (.Regidx 0) (.Regidx 21) .BNE).run ready = _
    rw [taken, if_neg h]
    exact congrArg (EStateM.Result.ok (ExecutionResult.Retire_Success ())) (put_replace _ _ _ _)

theorem excluded_gate {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 56 s) (family excluded : Address)
    (known : s.regs.get? .x20 = some family) (four : s.regs.get? .x19 = some excluded) :
    let next : Index := if family = excluded then 77 else 57
    let t := advance s (sitePC base next)
    BodyReplay base (returnPC initial) s [callerEvent base 56] t ∧ Cursor p initial base next t := by
  let ready := put s .nextPC (fallPC base 56)
  have current : ready.regs.get? .PC = some (sitePC base 56) := prepared_read _ (by decide) cursor.pc
  have h5 : ready.regs.get? .x20 = some family := prepared_read _ (by decide) known
  have h6 : ready.regs.get? .x19 = some excluded := prepared_read _ (by decide) four
  have read5 : (rX_bits (.Regidx 20)).run ready = .ok family ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x20 _ h5]
  have read6 : (rX_bits (.Regidx 19)).run ready = .ok excluded ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x19 _ h6]
  have dest := jump_eq base 56 77 70#64 (by decide)
  have taken : (execute_BTYPE 70 (.Regidx 19) (.Regidx 20) .BEQ).run ready =
      .ok (.Retire_Success ()) (if family = excluded then put ready .nextPC (sitePC base 77) else ready) := by
    simp only [execute_BTYPE, run_bind, read5, read6, show sign_extend (m := 64) (70 : BitVec 13) = 70#64 from rfl]
    by_cases h : family = excluded
    · have frame := cursor.frame.put .nextPC (fallPC base 56) rfl
      have allowed := permit_jump ready _ (site_even entry 77) (entry.platform.profile ready frame.stable).1
      simp only [h, beq_self_eq_true, if_true, run_pure, run_read ready .PC _ current, run_bind]
      change (jump_to (sitePC base 56 + 70#64)).run ready = _
      rw [dest]
      exact allowed
    · simp [h, RETIRE_SUCCESS]
  by_cases h : family = excluded
  · simp only [h, if_true]
    apply cursor.branch (j := 77) entry rfl
    change (execute_BTYPE 70 (.Regidx 19) (.Regidx 20) .BEQ).run ready = _
    rw [taken, if_pos h]
    exact congrArg (EStateM.Result.ok (ExecutionResult.Retire_Success ())) (put_replace _ _ _ _)
  · simp only [h, if_false]
    apply cursor.branch (j := 57) entry rfl
    change (execute_BTYPE 70 (.Regidx 19) (.Regidx 20) .BEQ).run ready = _
    rw [taken, if_neg h]
    change EStateM.Result.ok (ExecutionResult.Retire_Success ()) (put s .nextPC (fallPC base 56)) = _
    rw [fall_eq base 56 57 rfl]


theorem slot_family_aligned {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (i : Nat) (within : i < slots) :
    (slotBase p s i + 80#64).toNat % 8 = 0 := by
  have valid := entry.tableValid
  have align := entry.stateAligned
  unfold slots at within
  unfold slots stride at valid
  have a : (stateBase p s + 0x830#64).toNat = (stateBase p s).toNat + 0x830 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 0x830 < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  have b : (BitVec.ofNat 64 (i * 448)).toNat = i * 448 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have inner : (slotBase p s i).toNat = (stateBase p s).toNat + 0x830 + i * 448 := by
    unfold slotBase tableBase stride
    rw [BitVec.toNat_add, b, a, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 80 < 2^64), inner,
    Nat.mod_eq_of_lt (by omega : (stateBase p s).toNat + 0x830 + i * 448 + 80 < 2^64)]
  omega

theorem read_slot_family {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 57 s) (i : Nat) (within : i < slots)
    (pointer : s.regs.get? .x20 = some (slotBase p initial i)) :
    let location := slotBase p initial i + (80 : BitVec 12).signExtend 64
    let value := mappedBytes (view p initial) location 8
    let t := advanceData s (sitePC base 58) .x5 value
    BodyReplay base (returnPC initial) s [callerEvent base 57 location] t ∧ Cursor p initial base 58 t := by
  let address := slotBase p initial i
  let location := address + (80 : BitVec 12).signExtend 64
  let value := mappedBytes (view p initial) location 8
  let ready := put s .nextPC (sitePC base 58)
  have h : ready.regs.get? .x20 = some address := prepared_read _ (by decide) pointer
  have read : (rX_bits (.Regidx 20)).run ready = .ok address ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x20 _ h]
  have frame := cursor.frame.put .nextPC (sitePC base 58) rfl
  have span : ∀ j < 8, InputData p initial (address + (80 : BitVec 12).signExtend 64 + BitVec.ofNat 64 j) := by
    simpa using slot_input entry i 80 8 within (by decide)
  have grant := load_input_word entry frame (.Regidx 20) address ((80 : BitVec 12).signExtend 64)
    read span (slot_family_aligned entry i within)
  have same : mappedBytes (view p ready) location 8 = mappedBytes (view p initial) location 8 := by
    apply mapped_congr
    intro j hj
    exact input_unchanged entry frame (span j hj)
  rw [same] at grant
  have effect := execute_input_load 80 (.Regidx 20) (.Regidx 5) value grant (by rfl)
  have observed : effectiveAddress s (siteAt 57) = location := by
    change ((s.regs.get? .x20).getD 0) + 80#64 = location
    rw [pointer]
    rfl
  exact cursor.written entry .x5 value rfl (by decide) (by decide) rfl _ observed effect

theorem read_scan_candidate_family {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 58 s)
    (pointer : s.regs.get? .x9 = some (candidateBase initial)) :
    let location := candidateBase initial + (8 : BitVec 12).signExtend 64
    let value := mappedBytes (view p initial) location 8
    let t := advanceData s (sitePC base 59) .x6 value
    BodyReplay base (returnPC initial) s [callerEvent base 58 location] t ∧ Cursor p initial base 59 t := by
  let address := candidateBase initial
  let location := address + (8 : BitVec 12).signExtend 64
  let value := mappedBytes (view p initial) location 8
  let ready := put s .nextPC (sitePC base 59)
  have h : ready.regs.get? .x9 = some address := prepared_read _ (by decide) pointer
  have read : (rX_bits (.Regidx 9)).run ready = .ok address ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x9 _ h]
  have frame := cursor.frame.put .nextPC (sitePC base 59) rfl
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
  have effect := execute_input_load 8 (.Regidx 9) (.Regidx 6) value grant (by rfl)
  have observed : effectiveAddress s (siteAt 58) = location := by
    change ((s.regs.get? .x9).getD 0) + 8#64 = location
    rw [pointer]
    rfl
  exact cursor.written entry .x6 value rfl (by decide) (by decide) rfl _ observed effect

theorem scan_family_gate {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 59 s) (value expected : Address)
    (known : s.regs.get? .x5 = some value) (other : s.regs.get? .x6 = some expected) :
    let next : Index := if value = expected then 60 else 77
    let t := advance s (sitePC base next)
    BodyReplay base (returnPC initial) s [callerEvent base 59] t ∧ Cursor p initial base next t := by
  let ready := put s .nextPC (fallPC base 59)
  have current : ready.regs.get? .PC = some (sitePC base 59) := prepared_read _ (by decide) cursor.pc
  have known' : ready.regs.get? .x5 = some value := prepared_read _ (by decide) known
  have read : (rX_bits (.Regidx 5)).run ready = .ok value ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x5 _ known']
  have h6 : ready.regs.get? .x6 = some expected := prepared_read _ (by decide) other
  have zero : (rX_bits (.Regidx 6)).run ready = .ok expected ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x6 _ h6]
  have dest := jump_eq base 59 77 58#64 (by decide)
  have taken : (execute_BTYPE 58 (.Regidx 6) (.Regidx 5) .BNE).run ready =
      .ok (.Retire_Success ()) (if value = expected then ready else put ready .nextPC (sitePC base 77)) := by
    simp only [execute_BTYPE, run_bind, read, zero, show sign_extend (m := 64) (58 : BitVec 13) = 58#64 from rfl]
    by_cases h : value = expected
    · simp [h, RETIRE_SUCCESS]
    · have frame := cursor.frame.put .nextPC (fallPC base 59) rfl
      have allowed := permit_jump ready _ (site_even entry 77) (entry.platform.profile ready frame.stable).1
      have ne : (value != expected) = true := by simpa using h
      simp only [h, ne, if_true, if_false, run_pure, run_read ready .PC _ current, run_bind]
      change (jump_to (sitePC base 59 + 58#64)).run ready = _
      rw [dest]
      exact allowed
  by_cases h : value = expected
  · simp only [h, if_true]
    apply cursor.branch (j := 60) entry rfl
    change (execute_BTYPE 58 (.Regidx 6) (.Regidx 5) .BNE).run ready = _
    rw [taken, if_pos h]
    change EStateM.Result.ok (ExecutionResult.Retire_Success ()) (put s .nextPC (fallPC base 59)) = _
    rw [fall_eq base 59 60 rfl]
  · simp only [h, if_false]
    apply cursor.branch (j := 77) entry rfl
    change (execute_BTYPE 58 (.Regidx 6) (.Regidx 5) .BNE).run ready = _
    rw [taken, if_neg h]
    exact congrArg (EStateM.Result.ok (ExecutionResult.Retire_Success ())) (put_replace _ _ _ _)


theorem prefix_arguments {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 60 s)
    (slot candidate plen : Address) (hslot : s.regs.get? .x20 = some slot)
    (hcandidate : s.regs.get? .x9 = some candidate) (hprefix : s.regs.get? .x24 = some plen) :
    ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧ Cursor p initial base 63 t ∧
      t.regs.get? .x10 = some (slot + 88#64) ∧ t.regs.get? .x11 = some (candidate + 16#64) ∧
      t.regs.get? .x12 = some plen ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
        t.regs.get? r = s.regs.get? r := by
  let u := advanceData s (sitePC base 61) .x10 (slot + 88#64)
  have one : BodyReplay base (returnPC initial) s [callerEvent base 60] u ∧ Cursor p initial base 61 u :=
    cursor.written (j := 61) entry .x10 (slot + 88#64) rfl (by decide) (by decide) rfl 0 rfl (by
      let ready := put s .nextPC (sitePC base 61)
      have known : ready.regs.get? .x20 = some slot := prepared_read _ (by decide) hslot
      have rd : (rX_bits (.Regidx 20)).run ready = .ok slot ready := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x20 _ known]
      exact add_immediate 88 (.Regidx 20) (.Regidx 10) slot rd rfl)
  let v := advanceData u (sitePC base 62) .x11 (candidate + 16#64)
  have two : BodyReplay base (returnPC initial) u [callerEvent base 61] v ∧ Cursor p initial base 62 v :=
    one.2.written (j := 62) entry .x11 (candidate + 16#64) rfl (by decide) (by decide) rfl 0 rfl (by
      let ready := put u .nextPC (sitePC base 62)
      have known : ready.regs.get? .x9 = some candidate := by
        unfold ready u advanceData
        repeat rw [read_put_other _ _ _ _ (by decide)]
        exact hcandidate
      have rd : (rX_bits (.Regidx 9)).run ready = .ok candidate ready := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x9 _ known]
      exact add_immediate 16 (.Regidx 9) (.Regidx 11) candidate rd rfl)
  let w := advanceData v (sitePC base 63) .x12 plen
  have three : BodyReplay base (returnPC initial) v [callerEvent base 62] w ∧ Cursor p initial base 63 w :=
    two.2.written (j := 63) entry .x12 plen rfl (by decide) (by decide) rfl 0 rfl (by
      let ready := put v .nextPC (sitePC base 63)
      have known : ready.regs.get? .x24 = some plen := by
        unfold ready v u advanceData
        repeat rw [read_put_other _ _ _ _ (by decide)]
        exact hprefix
      have rd : (rX_bits (.Regidx 24)).run ready = .ok plen ready := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x24 _ known]
      have zero : (rX_bits (.Regidx 0)).run ready = .ok 0#64 ready := rfl
      change (execute_RTYPE (.Regidx 24) (.Regidx 0) (.Regidx 12) .ADD).run ready = _
      simp only [execute_RTYPE, run_bind, run_pure, rd, zero, BitVec.zero_add]
      rfl)
  refine ⟨w, _, one.1.append (two.1.append three.1), three.2, ?_, ?_, ?_, ?_⟩
  · unfold w v
    repeat rw [written_read _ _ (by decide) (by decide) (by decide)]
    exact written_value _ _ (by decide)
  · unfold w
    rw [written_read _ _ (by decide) (by decide) (by decide)]
    exact written_value _ _ (by decide)
  · exact written_value _ _ (by decide)
  · intro r hp hn h10 h11 h12
    unfold w v u advanceData
    repeat first | rw [read_put_other _ _ _ _ hp] | rw [read_put_other _ _ _ _ hn] |
      rw [read_put_other _ _ _ _ h10] | rw [read_put_other _ _ _ _ h11] |
      rw [read_put_other _ _ _ _ h12]

def enterPrefix (s : Machine) (base : Address) : Machine :=
  advanceData s (prefixTarget base) .x1 (sitePC base 64)

theorem invoke_prefix {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 63 s) :
    BodyReplay base (returnPC initial) s [callerEvent base 63] (enterPrefix s base) ∧
      Frame p initial (enterPrefix s base) ∧
      (enterPrefix s base).regs.get? .PC = some (prefixTarget base) ∧
      (enterPrefix s base).regs.get? .x1 = some (sitePC base 64) ∧
      (enterPrefix s base).regs.get? .x2 = some (stack initial).base ∧
      SpillsIntact p initial (enterPrefix s base) := by
  let ready := put s .nextPC (sitePC base 64)
  have pc : ready.regs.get? .PC = some (sitePC base 63) := prepared_read _ (by decide) cursor.pc
  have next : ready.regs.get? .nextPC = some (sitePC base 64) := read_put _ _ _
  have target : sitePC base 63 + (-246 : BitVec 21).signExtend 64 = prefixTarget base := by
    simp only [sitePC, prefixTarget, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have targetNat : (prefixTarget base).toNat = base.toNat - 64 :=
    BitVec.toNat_sub_of_le (by change 64 ≤ base.toNat; have h := entry.codeBelow; omega)
  have aligned : Sail.BitVec.access (sitePC base 63 + (-246 : BitVec 21).signExtend 64) 0 = 0#1 := by
    rw [target]
    apply halfword_aligned_of_toNat
    rw [targetNat]
    have h := entry.alignment
    omega
  have frame := cursor.frame.put .nextPC (sitePC base 64) rfl
  have native := jump_link (-246) (sitePC base 63) (sitePC base 64) pc next aligned
    (entry.platform.profile ready frame.stable).1
  have effect : (executeScalar (siteAt 63).scalar).run (put s .nextPC (fallPC base 63)) =
      .ok (.Retire_Success ()) (put (put s .nextPC (prefixTarget base)) .x1 (sitePC base 64)) := by
    rw [fall_eq base 63 64 rfl]
    rw [target] at native
    simpa only [ready, put_replace] using native
  have nextRead : (put (put s .nextPC (prefixTarget base)) .x1 (sitePC base 64)).regs.get? .nextPC =
      some (prefixTarget base) := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have replay := retire_at entry cursor.frame (site_mem 63) cursor.pc effect nextRead
  refine ⟨?_, advance_data_frame cursor.frame _ .x1 _ rfl, read_put _ _ _, ?_, ?_, cursor.spills⟩
  · simpa [enterPrefix, advanceData, callerEvent, sitePC, observed] using replay
  · exact written_value _ _ (by decide)
  · exact written_read _ _ (by decide) (by decide) (by decide) cursor.stackReg

theorem read_slot_scope {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 74 s) (i : Nat) (within : i < slots)
    (pointer : s.regs.get? .x20 = some (slotBase p initial i)) :
    let location := slotBase p initial i + (105 : BitVec 12).signExtend 64
    let value := (view p initial).byteAt location
    let t := advanceData s (sitePC base 75) .x5 (value.zeroExtend 64)
    BodyReplay base (returnPC initial) s [callerEvent base 74 location] t ∧ Cursor p initial base 75 t := by
  let origin := slotBase p initial i
  let location := origin + (105 : BitVec 12).signExtend 64
  let value := (view p initial).byteAt location
  let ready := put s .nextPC (sitePC base 75)
  have reg : ready.regs.get? .x20 = some origin := prepared_read _ (by decide) pointer
  have read : (rX_bits (.Regidx 20)).run ready = .ok origin ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x20 _ reg]
  have frame := cursor.frame.put .nextPC (sitePC base 75) rfl
  have loan : InputData p initial location := by
    have valid := slot_input entry i 105 1 within (by decide) 0 (by decide)
    simpa only [BitVec.add_zero] using valid
  have grant := load_input_byte entry frame (.Regidx 20) origin ((105 : BitVec 12).signExtend 64) read loan
  have same := input_unchanged entry frame loan
  rw [same] at grant
  have effect := execute_input_byte 105 (.Regidx 20) (.Regidx 5) value grant (by rfl)
  have observed : effectiveAddress s (siteAt 74) = location := by
    change ((s.regs.get? .x20).getD 0) + 105#64 = location
    rw [pointer]
    rfl
  exact cursor.written entry .x5 (value.zeroExtend 64) rfl (by decide) (by decide) rfl _ observed effect

theorem scope_gate {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 75 s) (value expected : Address)
    (known : s.regs.get? .x5 = some value) (other : s.regs.get? .x18 = some expected) :
    let next : Index := if value = expected then 76 else 77
    let t := advance s (sitePC base next)
    BodyReplay base (returnPC initial) s [callerEvent base 75] t ∧ Cursor p initial base next t := by
  let ready := put s .nextPC (fallPC base 75)
  have current : ready.regs.get? .PC = some (sitePC base 75) := prepared_read _ (by decide) cursor.pc
  have known' : ready.regs.get? .x5 = some value := prepared_read _ (by decide) known
  have read : (rX_bits (.Regidx 5)).run ready = .ok value ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x5 _ known']
  have h6 : ready.regs.get? .x18 = some expected := prepared_read _ (by decide) other
  have zero : (rX_bits (.Regidx 18)).run ready = .ok expected ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x18 _ h6]
  have dest := jump_eq base 75 77 6#64 (by decide)
  have taken : (execute_BTYPE 6 (.Regidx 18) (.Regidx 5) .BNE).run ready =
      .ok (.Retire_Success ()) (if value = expected then ready else put ready .nextPC (sitePC base 77)) := by
    simp only [execute_BTYPE, run_bind, read, zero, show sign_extend (m := 64) (6 : BitVec 13) = 6#64 from rfl]
    by_cases h : value = expected
    · simp [h, RETIRE_SUCCESS]
    · have frame := cursor.frame.put .nextPC (fallPC base 75) rfl
      have allowed := permit_jump ready _ (site_even entry 77) (entry.platform.profile ready frame.stable).1
      have ne : (value != expected) = true := by simpa using h
      simp only [h, ne, if_true, if_false, run_pure, run_read ready .PC _ current, run_bind]
      change (jump_to (sitePC base 75 + 6#64)).run ready = _
      rw [dest]
      exact allowed
  by_cases h : value = expected
  · simp only [h, if_true]
    apply cursor.branch (j := 76) entry rfl
    change (execute_BTYPE 6 (.Regidx 18) (.Regidx 5) .BNE).run ready = _
    rw [taken, if_pos h]
    change EStateM.Result.ok (ExecutionResult.Retire_Success ()) (put s .nextPC (fallPC base 75)) = _
    rw [fall_eq base 75 76 rfl]
  · simp only [h, if_false]
    apply cursor.branch (j := 77) entry rfl
    change (execute_BTYPE 6 (.Regidx 18) (.Regidx 5) .BNE).run ready = _
    rw [taken, if_neg h]
    exact congrArg (EStateM.Result.ok (ExecutionResult.Retire_Success ())) (put_replace _ _ _ _)



theorem increment_total {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 73 s) (count : Address)
    (known : s.regs.get? .x22 = some count) :
    let t := advanceData s (sitePC base 74) .x22 (count + 1#64)
    BodyReplay base (returnPC initial) s [callerEvent base 73] t ∧ Cursor p initial base 74 t := by
  apply cursor.written entry .x22 (count + 1#64) rfl (by decide) (by decide) rfl 0 rfl
  let ready := put s .nextPC (sitePC base 74)
  have h : ready.regs.get? .x22 = some count := prepared_read _ (by decide) known
  have rd : (rX_bits (.Regidx 22)).run ready = .ok count ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x22 _ h]
  exact add_immediate 1 (.Regidx 22) (.Regidx 22) count rd rfl

theorem increment_bucket {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 76 s) (count : Address)
    (known : s.regs.get? .x23 = some count) :
    let t := advanceData s (sitePC base 77) .x23 (count + 1#64)
    BodyReplay base (returnPC initial) s [callerEvent base 76] t ∧ Cursor p initial base 77 t := by
  apply cursor.written entry .x23 (count + 1#64) rfl (by decide) (by decide) rfl 0 rfl
  let ready := put s .nextPC (sitePC base 77)
  have h : ready.regs.get? .x23 = some count := prepared_read _ (by decide) known
  have rd : (rX_bits (.Regidx 23)).run ready = .ok count ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x23 _ h]
  exact add_immediate 1 (.Regidx 23) (.Regidx 23) count rd rfl

theorem prefix_result_gate {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 64 s) (value : Address)
    (known : s.regs.get? .x10 = some value) :
    let next : Index := if value = 0#64 then 77 else 65
    let t := advance s (sitePC base next)
    BodyReplay base (returnPC initial) s [callerEvent base 64] t ∧ Cursor p initial base next t := by
  let ready := put s .nextPC (fallPC base 64)
  have current : ready.regs.get? .PC = some (sitePC base 64) :=
    prepared_read _ (by decide) cursor.pc
  have known' : ready.regs.get? .x10 = some value := prepared_read _ (by decide) known
  have read : (rX_bits (.Regidx 10)).run ready = .ok value ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x10 _ known']
  have zero : (rX_bits (.Regidx 0)).run ready = .ok 0#64 ready := rfl
  have dest := jump_eq base 64 77 40#64 (by decide)
  have taken : (execute_BTYPE 40 (.Regidx 0) (.Regidx 10) .BEQ).run ready =
      .ok (.Retire_Success ()) (if value = 0#64 then put ready .nextPC (sitePC base 77) else ready) := by
    simp only [execute_BTYPE, run_bind, read, zero, show sign_extend (m := 64) (40 : BitVec 13) = 40#64 from rfl]
    by_cases h : value = 0#64
    · have frame := cursor.frame.put .nextPC (fallPC base 64) rfl
      have allowed := permit_jump ready _ (site_even entry 77) (entry.platform.profile ready frame.stable).1
      simp only [h, beq_self_eq_true, if_true, run_pure, run_read ready .PC _ current, run_bind]
      change (jump_to (sitePC base 64 + 40#64)).run ready = _
      rw [dest]
      exact allowed
    · simp [h, RETIRE_SUCCESS]
  by_cases h : value = 0#64
  · simp only [h, if_true]
    apply cursor.branch (j := 77) entry rfl
    change (execute_BTYPE 40 (.Regidx 0) (.Regidx 10) .BEQ).run ready = _
    rw [taken, if_pos h]
    exact congrArg (EStateM.Result.ok (ExecutionResult.Retire_Success ())) (put_replace _ _ _ _)
  · simp only [h, if_false]
    apply cursor.branch (j := 65) entry rfl
    change (execute_BTYPE 40 (.Regidx 0) (.Regidx 10) .BEQ).run ready = _
    rw [taken, if_neg h]
    change EStateM.Result.ok (ExecutionResult.Retire_Success ()) (put s .nextPC (fallPC base 64)) = _
    rw [fall_eq base 64 65 rfl]


def enterSlotLAN (s : Machine) (base : Address) : Machine :=
  advanceData s (lanTarget base) .x1 (sitePC base 72)

theorem invoke_slot_lan {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 71 s) :
    BodyReplay base (returnPC initial) s [callerEvent base 71] (enterSlotLAN s base) ∧
      Frame p initial (enterSlotLAN s base) ∧
      (enterSlotLAN s base).regs.get? .PC = some (lanTarget base) ∧
      (enterSlotLAN s base).regs.get? .x1 = some (sitePC base 72) ∧
      (enterSlotLAN s base).regs.get? .x2 = some (stack initial).base ∧
      SpillsIntact p initial (enterSlotLAN s base) := by
  let ready := put s .nextPC (sitePC base 72)
  have pc : ready.regs.get? .PC = some (sitePC base 71) := prepared_read _ (by decide) cursor.pc
  have next : ready.regs.get? .nextPC = some (sitePC base 72) := read_put _ _ _
  have target : sitePC base 71 + (-448 : BitVec 21).signExtend 64 = lanTarget base := by
    simp only [sitePC, lanTarget, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have targetNat : (lanTarget base).toNat = base.toNat - 240 := BitVec.toNat_sub_of_le entry.codeBelow
  have aligned : Sail.BitVec.access (sitePC base 71 + (-448 : BitVec 21).signExtend 64) 0 = 0#1 := by
    rw [target]
    apply halfword_aligned_of_toNat
    rw [targetNat]
    have h := entry.alignment
    omega
  have frame := cursor.frame.put .nextPC (sitePC base 72) rfl
  have native := jump_link (-448) (sitePC base 71) (sitePC base 72) pc next aligned
    (entry.platform.profile ready frame.stable).1
  have effect : (executeScalar (siteAt 71).scalar).run (put s .nextPC (fallPC base 71)) =
      .ok (.Retire_Success ()) (put (put s .nextPC (lanTarget base)) .x1 (sitePC base 72)) := by
    rw [fall_eq base 71 72 rfl]
    rw [target] at native
    simpa only [ready, put_replace] using native
  have nextRead : (put (put s .nextPC (lanTarget base)) .x1 (sitePC base 72)).regs.get? .nextPC =
      some (lanTarget base) := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have replay := retire_at entry cursor.frame (site_mem 71) cursor.pc effect nextRead
  refine ⟨?_, advance_data_frame cursor.frame _ .x1 _ rfl, read_put _ _ _, ?_, ?_, cursor.spills⟩
  · simpa [enterSlotLAN, advanceData, callerEvent, sitePC, observed] using replay
  · exact written_value _ _ (by decide)
  · exact written_read _ _ (by decide) (by decide) (by decide) cursor.stackReg


theorem slot_lan_argument {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 70 s) (slot : Address)
    (known : s.regs.get? .x20 = some slot) :
    let t := advanceData s (sitePC base 71) .x10 (slot + 72#64)
    BodyReplay base (returnPC initial) s [callerEvent base 70] t ∧ Cursor p initial base 71 t := by
  apply cursor.written entry .x10 (slot + 72#64) rfl (by decide) (by decide) rfl 0 rfl
  let ready := put s .nextPC (sitePC base 71)
  have h : ready.regs.get? .x20 = some slot := prepared_read _ (by decide) known
  have rd : (rX_bits (.Regidx 20)).run ready = .ok slot ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x20 _ h]
  exact add_immediate 72 (.Regidx 20) (.Regidx 10) slot rd rfl

theorem scan_lan_address {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 65 s)
    (state : s.regs.get? .x25 = some (stateBase p initial)) :
    ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧ Cursor p initial base 68 t ∧
      t.regs.get? .x17 = some (stateBase p initial + 0x828#64) ∧
      t.regs.get? .x5 = s.regs.get? .x5 ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x17 → t.regs.get? r = s.regs.get? r := by
  let u := advanceData s (sitePC base 66) .x17 4096#64
  have one : BodyReplay base (returnPC initial) s [callerEvent base 65] u ∧ Cursor p initial base 66 u :=
    cursor.written (j := 66) entry .x17 4096#64 rfl (by decide) (by decide) rfl 0 rfl (by rfl)
  let v := advanceData u (sitePC base 67) .x17 0x828#64
  have two : BodyReplay base (returnPC initial) u [callerEvent base 66] v ∧ Cursor p initial base 67 v :=
    one.2.written (j := 67) entry .x17 0x828#64 rfl (by decide) (by decide) rfl 0 rfl (by
      let ready := put u .nextPC (sitePC base 67)
      have known : ready.regs.get? .x17 = some 4096#64 :=
        prepared_read _ (by decide) (written_value _ _ (by decide))
      have rd : (rX_bits (.Regidx 17)).run ready = .ok 4096#64 ready := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x17 _ known]
      have calculation : 4096#64 + ((-2008 : BitVec 12).signExtend 64) = 0x828#64 := by bv_decide
      rw [← calculation]
      exact add_immediate (-2008) (.Regidx 17) (.Regidx 17) 4096#64 rd rfl)
  let w := advanceData v (sitePC base 68) .x17 (stateBase p initial + 0x828#64)
  have three : BodyReplay base (returnPC initial) v [callerEvent base 67] w ∧ Cursor p initial base 68 w :=
    two.2.written (j := 68) entry .x17 (stateBase p initial + 0x828#64) rfl (by decide) (by decide) rfl 0 rfl (by
      let ready := put v .nextPC (sitePC base 68)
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

theorem scan_read_lan_policy {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 68 s)
    (pointer : s.regs.get? .x17 = some (stateBase p initial + 0x828#64)) :
    let location := (stateBase p initial + 0x828#64) + (0 : BitVec 12).signExtend 64
    let value := mappedBytes (view p initial) location 8
    let t := advanceData s (sitePC base 69) .x5 value
    BodyReplay base (returnPC initial) s [callerEvent base 68 location] t ∧
      Cursor p initial base 69 t := by
  let address := stateBase p initial + 0x828#64
  let location := address + (0 : BitVec 12).signExtend 64
  let value := mappedBytes (view p initial) location 8
  let ready := put s .nextPC (sitePC base 69)
  have h : ready.regs.get? .x17 = some address := prepared_read _ (by decide) pointer
  have read : (rX_bits (.Regidx 17)).run ready = .ok address ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x17 _ h]
  have frame := cursor.frame.put .nextPC (sitePC base 69) rfl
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
  have observed : effectiveAddress s (siteAt 68) = location := by
    change ((s.regs.get? .x17).getD 0) + 0#64 = location
    rw [pointer]
    rfl
  exact cursor.written entry .x5 value rfl (by decide) (by decide) rfl _ observed effect

theorem scan_lan_policy_gate {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 69 s) (value : Address)
    (known : s.regs.get? .x5 = some value) :
    let next : Index := if value = 0#64 then 70 else 73
    let t := advance s (sitePC base next)
    BodyReplay base (returnPC initial) s [callerEvent base 69] t ∧ Cursor p initial base next t := by
  let ready := put s .nextPC (fallPC base 69)
  have current : ready.regs.get? .PC = some (sitePC base 69) := prepared_read _ (by decide) cursor.pc
  have known' : ready.regs.get? .x5 = some value := prepared_read _ (by decide) known
  have read : (rX_bits (.Regidx 5)).run ready = .ok value ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x5 _ known']
  have zero : (rX_bits (.Regidx 0)).run ready = .ok 0#64 ready := rfl
  have dest := jump_eq base 69 73 14#64 (by decide)
  have taken : (execute_BTYPE 14 (.Regidx 0) (.Regidx 5) .BNE).run ready =
      .ok (.Retire_Success ()) (if value = 0#64 then ready else put ready .nextPC (sitePC base 73)) := by
    simp only [execute_BTYPE, run_bind, read, zero, show sign_extend (m := 64) (14 : BitVec 13) = 14#64 from rfl]
    by_cases h : value = 0#64
    · simp [h, RETIRE_SUCCESS]
    · have frame := cursor.frame.put .nextPC (fallPC base 69) rfl
      have allowed := permit_jump ready _ (site_even entry 73) (entry.platform.profile ready frame.stable).1
      have ne : (value != 0#64) = true := by simpa using h
      simp only [h, ne, if_true, if_false, run_pure, run_read ready .PC _ current, run_bind]
      change (jump_to (sitePC base 69 + 14#64)).run ready = _
      rw [dest]
      exact allowed
  by_cases h : value = 0#64
  · simp only [h, if_true]
    apply cursor.branch (j := 70) entry rfl
    change (execute_BTYPE 14 (.Regidx 0) (.Regidx 5) .BNE).run ready = _
    rw [taken, if_pos h]
    change EStateM.Result.ok (ExecutionResult.Retire_Success ()) (put s .nextPC (fallPC base 69)) = _
    rw [fall_eq base 69 70 rfl]
  · simp only [h, if_false]
    apply cursor.branch (j := 73) entry rfl
    change (execute_BTYPE 14 (.Regidx 0) (.Regidx 5) .BNE).run ready = _
    rw [taken, if_neg h]
    exact congrArg (EStateM.Result.ok (ExecutionResult.Retire_Success ())) (put_replace _ _ _ _)

theorem scan_lan_result_gate {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 72 s) (value : Address)
    (known : s.regs.get? .x10 = some value) :
    let next : Index := if value = 0#64 then 73 else 77
    let t := advance s (sitePC base next)
    BodyReplay base (returnPC initial) s [callerEvent base 72] t ∧ Cursor p initial base next t := by
  let ready := put s .nextPC (fallPC base 72)
  have current : ready.regs.get? .PC = some (sitePC base 72) := prepared_read _ (by decide) cursor.pc
  have known' : ready.regs.get? .x10 = some value := prepared_read _ (by decide) known
  have read : (rX_bits (.Regidx 10)).run ready = .ok value ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x10 _ known']
  have zero : (rX_bits (.Regidx 0)).run ready = .ok 0#64 ready := rfl
  have dest := jump_eq base 72 77 14#64 (by decide)
  have taken : (execute_BTYPE 14 (.Regidx 0) (.Regidx 10) .BNE).run ready =
      .ok (.Retire_Success ()) (if value = 0#64 then ready else put ready .nextPC (sitePC base 77)) := by
    simp only [execute_BTYPE, run_bind, read, zero, show sign_extend (m := 64) (14 : BitVec 13) = 14#64 from rfl]
    by_cases h : value = 0#64
    · simp [h, RETIRE_SUCCESS]
    · have frame := cursor.frame.put .nextPC (fallPC base 72) rfl
      have allowed := permit_jump ready _ (site_even entry 77) (entry.platform.profile ready frame.stable).1
      have ne : (value != 0#64) = true := by simpa using h
      simp only [h, ne, if_true, if_false, run_pure, run_read ready .PC _ current, run_bind]
      change (jump_to (sitePC base 72 + 14#64)).run ready = _
      rw [dest]
      exact allowed
  by_cases h : value = 0#64
  · simp only [h, if_true]
    apply cursor.branch (j := 73) entry rfl
    change (execute_BTYPE 14 (.Regidx 0) (.Regidx 10) .BNE).run ready = _
    rw [taken, if_pos h]
    change EStateM.Result.ok (ExecutionResult.Retire_Success ()) (put s .nextPC (fallPC base 72)) = _
    rw [fall_eq base 72 73 rfl]
  · simp only [h, if_false]
    apply cursor.branch (j := 77) entry rfl
    change (execute_BTYPE 14 (.Regidx 0) (.Regidx 10) .BNE).run ready = _
    rw [taken, if_neg h]
    exact congrArg (EStateM.Result.ok (ExecutionResult.Retire_Success ())) (put_replace _ _ _ _)


theorem inactive_slot_round {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 54 s)
    (i : Nat) (within : i < slots) (count : Address)
    (pointer : s.regs.get? .x20 = some (slotBase p initial i))
    (counter : s.regs.get? .x21 = some count)
    (inactive : (view p initial).byteAt (slotBase p initial i + 104#64) = 0#8) :
    ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧
      Cursor p initial base (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) t ∧
      t.regs.get? .x20 = some (slotBase p initial i + 448#64) ∧
      t.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → r ≠ .x20 → r ≠ .x21 →
        t.regs.get? r = s.regs.get? r := by
  let u := advanceData s (sitePC base 55) .x5 0#64
  have first := read_slot_active entry cursor i within pointer
  change BodyReplay base (returnPC initial) s [callerEvent base 54 (slotBase p initial i + 104#64)]
      (advanceData s (sitePC base 55) .x5 (((view p initial).byteAt (slotBase p initial i + 104#64)).zeroExtend 64)) ∧
    Cursor p initial base 55
      (advanceData s (sitePC base 55) .x5 (((view p initial).byteAt (slotBase p initial i + 104#64)).zeroExtend 64)) at first
  rw [inactive] at first
  change BodyReplay base (returnPC initial) s [callerEvent base 54 (slotBase p initial i + 104#64)] u ∧ Cursor p initial base 55 u at first
  have value : u.regs.get? .x5 = some 0#64 := written_value _ _ (by decide)
  have gate := slot_active_gate entry first.2 0#64 value
  let v := advance u (sitePC base 77)
  have hp : v.regs.get? .x20 = some (slotBase p initial i) := by
    unfold v advance u advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact pointer
  have hc : v.regs.get? .x21 = some count := by
    unfold v advance u advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact counter
  obtain ⟨w, tw, run, atEnd, hp', hc', preserved⟩ := scan_advance entry gate.2 _ _ hp hc
  let z := advance w (sitePC base (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54))
  have last := scan_repeat_gate entry atEnd _ hc'
  refine ⟨z, _, first.1.append (gate.1.append (run.append last.1)), last.2, ?_, ?_, ?_⟩
  · unfold z advance
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact hp'
  · unfold z advance
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact hc'
  · intro r hp hn h5 h20 h21
    unfold z advance
    repeat first | rw [read_put_other _ _ _ _ hp] | rw [read_put_other _ _ _ _ hn]
    rw [preserved r hp hn h20 h21]
    unfold u advance advanceData
    repeat first | rw [read_put_other _ _ _ _ hp] | rw [read_put_other _ _ _ _ hn] |
      rw [read_put_other _ _ _ _ h5]

theorem candidate_lan_result_gate {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 36 s) (value : Address)
    (known : s.regs.get? .x10 = some value) :
    let next : Index := if value = 0#64 then 37 else 93
    let t := advance s (sitePC base next)
    BodyReplay base (returnPC initial) s [callerEvent base 36] t ∧ Cursor p initial base next t := by
  let ready := put s .nextPC (fallPC base 36)
  have current : ready.regs.get? .PC = some (sitePC base 36) := prepared_read _ (by decide) cursor.pc
  have known' : ready.regs.get? .x10 = some value := prepared_read _ (by decide) known
  have read : (rX_bits (.Regidx 10)).run ready = .ok value ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x10 _ known']
  have zero : (rX_bits (.Regidx 0)).run ready = .ok 0#64 ready := rfl
  have dest := jump_eq base 36 93 184#64 (by decide)
  have taken : (execute_BTYPE 184 (.Regidx 0) (.Regidx 10) .BNE).run ready =
      .ok (.Retire_Success ()) (if value = 0#64 then ready else put ready .nextPC (sitePC base 93)) := by
    simp only [execute_BTYPE, run_bind, read, zero, show sign_extend (m := 64) (184 : BitVec 13) = 184#64 from rfl]
    by_cases h : value = 0#64
    · simp [h, RETIRE_SUCCESS]
    · have frame := cursor.frame.put .nextPC (fallPC base 36) rfl
      have allowed := permit_jump ready _ (site_even entry 93) (entry.platform.profile ready frame.stable).1
      have ne : (value != 0#64) = true := by simpa using h
      simp only [h, ne, if_true, if_false, run_pure, run_read ready .PC _ current, run_bind]
      change (jump_to (sitePC base 36 + 184#64)).run ready = _
      rw [dest]
      exact allowed
  by_cases h : value = 0#64
  · simp only [h, if_true]
    apply cursor.branch (j := 37) entry rfl
    change (execute_BTYPE 184 (.Regidx 0) (.Regidx 10) .BNE).run ready = _
    rw [taken, if_pos h]
    change EStateM.Result.ok (ExecutionResult.Retire_Success ()) (put s .nextPC (fallPC base 36)) = _
    rw [fall_eq base 36 37 rfl]
  · simp only [h, if_false]
    apply cursor.branch (j := 93) entry rfl
    change (execute_BTYPE 184 (.Regidx 0) (.Regidx 10) .BNE).run ready = _
    rw [taken, if_neg h]
    exact congrArg (EStateM.Result.ok (ExecutionResult.Retire_Success ())) (put_replace _ _ _ _)



theorem excluded_slot_round {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 54 s)
    (i : Nat) (within : i < slots) (count : Address)
    (pointer : s.regs.get? .x20 = some (slotBase p initial i))
    (excluded : s.regs.get? .x19 = some (slotBase p initial i))
    (counter : s.regs.get? .x21 = some count)
    (active : (view p initial).byteAt (slotBase p initial i + 104#64) ≠ 0#8) :
    ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧
      Cursor p initial base (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) t ∧
      t.regs.get? .x20 = some (slotBase p initial i + 448#64) ∧
      t.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → r ≠ .x20 → r ≠ .x21 →
        t.regs.get? r = s.regs.get? r := by
  let value := (view p initial).byteAt (slotBase p initial i + 104#64)
  let u := advanceData s (sitePC base 55) .x5 (value.zeroExtend 64)
  have first := read_slot_active entry cursor i within pointer
  have valueReg : u.regs.get? .x5 = some (value.zeroExtend 64) := written_value _ _ (by decide)
  have nz : value.zeroExtend 64 ≠ 0#64 := by
    have h : value ≠ 0#8 := active
    intro zero
    apply h
    apply BitVec.eq_of_toNat_eq
    have n := congrArg BitVec.toNat zero
    have small : value.toNat < 2^64 := Nat.lt_trans value.isLt (by decide)
    simpa [Nat.mod_eq_of_lt small] using n
  have gate := slot_active_gate entry first.2 (value.zeroExtend 64) valueReg
  simp only [if_neg nz] at gate
  let v := advance u (sitePC base 56)
  have hp : v.regs.get? .x20 = some (slotBase p initial i) := by
    unfold v advance u advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact pointer
  have he : v.regs.get? .x19 = some (slotBase p initial i) := by
    unfold v advance u advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact excluded
  have hc : v.regs.get? .x21 = some count := by
    unfold v advance u advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact counter
  have skip := excluded_gate entry gate.2 _ _ hp he
  simp only [if_true] at skip
  let w := advance v (sitePC base 77)
  change BodyReplay base (returnPC initial) v [callerEvent base 56] w ∧ Cursor p initial base 77 w at skip
  have wp : w.regs.get? .x20 = some (slotBase p initial i) := by
    unfold w advance
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact hp
  have wc : w.regs.get? .x21 = some count := by
    unfold w advance
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact hc
  obtain ⟨x, tx, run, atEnd, hp', hc', preserved⟩ := scan_advance entry skip.2 _ _ wp wc
  let z := advance x (sitePC base (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54))
  have last := scan_repeat_gate entry atEnd _ hc'
  refine ⟨z, _, first.1.append (gate.1.append (skip.1.append (run.append last.1))), last.2, ?_, ?_, ?_⟩
  · unfold z advance
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact hp'
  · unfold z advance
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact hc'
  · intro r hpc hn h5 h20 h21
    unfold z advance
    repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn]
    rw [preserved r hpc hn h20 h21]
    unfold w v u advance advanceData
    repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] |
      rw [read_put_other _ _ _ _ h5]


theorem family_mismatch_round {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 57 s)
    (i : Nat) (within : i < slots) (count : Address)
    (pointer : s.regs.get? .x20 = some (slotBase p initial i))
    (candidate : s.regs.get? .x9 = some (candidateBase initial))
    (counter : s.regs.get? .x21 = some count)
    (different : mappedBytes (view p initial) (slotBase p initial i + 80#64) 8 ≠
      mappedBytes (view p initial) (candidateBase initial + 8#64) 8) :
    ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧
      Cursor p initial base (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) t ∧
      t.regs.get? .x20 = some (slotBase p initial i + 448#64) ∧
      t.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      t.regs.get? .x22 = s.regs.get? .x22 ∧ t.regs.get? .x23 = s.regs.get? .x23 ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → r ≠ .x6 → r ≠ .x20 → r ≠ .x21 →
        t.regs.get? r = s.regs.get? r := by
  let a := mappedBytes (view p initial) (slotBase p initial i + 80#64) 8
  let b := mappedBytes (view p initial) (candidateBase initial + 8#64) 8
  let u := advanceData s (sitePC base 58) .x5 a
  have first := read_slot_family entry cursor i within pointer
  have cp : u.regs.get? .x9 = some (candidateBase initial) :=
    written_read _ _ (by decide) (by decide) (by decide) candidate
  let v := advanceData u (sitePC base 59) .x6 b
  have second := read_scan_candidate_family entry first.2 cp
  have ha : v.regs.get? .x5 = some a :=
    written_read _ _ (by decide) (by decide) (by decide) (written_value _ _ (by decide))
  have hb : v.regs.get? .x6 = some b := written_value _ _ (by decide)
  have gate := scan_family_gate entry second.2 a b ha hb
  have neq : a ≠ b := different
  dsimp only at gate
  rw [if_neg neq] at gate
  let w := advance v (sitePC base 77)
  have hp : w.regs.get? .x20 = some (slotBase p initial i) := by
    unfold w v u advance advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact pointer
  have hc : w.regs.get? .x21 = some count := by
    unfold w v u advance advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact counter
  obtain ⟨x, tail, run, atEnd, hp', hc', preserved⟩ := scan_advance entry gate.2 _ _ hp hc
  let z := advance x (sitePC base (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54))
  have last := scan_repeat_gate entry atEnd _ hc'
  refine ⟨z, _, first.1.append (second.1.append (gate.1.append (run.append last.1))), last.2, ?_, ?_, ?_, ?_, ?_⟩
  · unfold z advance
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact hp'
  · unfold z advance
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact hc'
  · unfold z advance
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [preserved .x22 (by decide) (by decide) (by decide) (by decide)]
    unfold advance advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
  · unfold z advance
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [preserved .x23 (by decide) (by decide) (by decide) (by decide)]
    unfold advance advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
  · intro r hpc hn h5 h6 h20 h21
    unfold z advance
    repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn]
    rw [preserved r hpc hn h20 h21]
    unfold advance advanceData
    repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h5] | rw [read_put_other _ _ _ _ h6]


theorem finish_scan_iteration {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 77 s)
    (pointer count : Address) (hp : s.regs.get? .x20 = some pointer)
    (hc : s.regs.get? .x21 = some count) :
    ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧
      Cursor p initial base (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) t ∧
      t.regs.get? .x20 = some (pointer + 448#64) ∧
      t.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x20 → r ≠ .x21 → t.regs.get? r = s.regs.get? r := by
  obtain ⟨u, steps, run, atEnd, hp', hc', preserved⟩ := scan_advance entry cursor pointer count hp hc
  let t := advance u (sitePC base (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54))
  have last := scan_repeat_gate entry atEnd _ hc'
  refine ⟨t, _, run.append last.1, last.2, ?_, ?_, ?_⟩
  · unfold t advance
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact hp'
  · unfold t advance
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact hc'
  · intro r hpc hn h20 h21
    unfold t advance
    repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn]
    exact preserved r hpc hn h20 h21


theorem count_matching_slot {p : Placement} {initial s : Machine} {base : Address}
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
    refine ⟨z, _, first.1.append (second.1.append (gate.1.append inc.1)), inc.2, ?_, ?_, ?_, ?_, ?_⟩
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
    · intro r hpc hn h5 h22 h23
      unfold z w v u advance advanceData
      repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h5] | rw [read_put_other _ _ _ _ h22] | rw [read_put_other _ _ _ _ h23]
  · dsimp only at gate
    rw [if_neg same] at gate
    let w := advance v (sitePC base 77)
    refine ⟨w, _, first.1.append (second.1.append gate.1), gate.2, ?_, ?_, ?_, ?_, ?_⟩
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
    · intro r hpc hn h5 h22 h23
      unfold w v u advance advanceData
      repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h5] | rw [read_put_other _ _ _ _ h22]


theorem counted_slot_round {p : Placement} {initial s : Machine} {base : Address}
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
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → t.regs.get? r = s.regs.get? r := by
  obtain ⟨u, tr, run, atEnd, hp, hc, ht, hb, kept⟩ :=
    count_matching_slot entry cursor i within total bucketCount bucket count pointer totalReg bucketReg wanted countReg
  obtain ⟨t, tr', run', atNext, hp', hc', kept'⟩ := finish_scan_iteration entry atEnd _ count hp hc
  refine ⟨t, tr ++ tr', run.append run', atNext, hp', hc', ?_, ?_, ?_⟩
  · exact (kept' .x22 (by decide) (by decide) (by decide) (by decide)).trans ht
  · exact (kept' .x23 (by decide) (by decide) (by decide) (by decide)).trans hb
  · intro r hpc hn h5 h20 h21 h22 h23
    exact (kept' r hpc hn h20 h21).trans (kept r hpc hn h5 h22 h23)


theorem enabled_scan_lan_bypass {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 65 s)
    (state : s.regs.get? .x25 = some (stateBase p initial))
    (enabled : mappedBytes (view p initial) ((stateBase p initial + 0x828#64) + (0 : BitVec 12).signExtend 64) 8 ≠ 0#64) :
    ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧ Cursor p initial base 73 t ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x17 → r ≠ .x5 → t.regs.get? r = s.regs.get? r := by
  obtain ⟨u, tr, run, atLoad, address, _, kept⟩ := scan_lan_address entry cursor state
  let location := (stateBase p initial + 0x828#64) + (0 : BitVec 12).signExtend 64
  let value := mappedBytes (view p initial) location 8
  let v := advanceData u (sitePC base 69) .x5 value
  have load := scan_read_lan_policy entry atLoad address
  have known : v.regs.get? .x5 = some value := written_value _ _ (by decide)
  have branch := scan_lan_policy_gate entry load.2 value known
  rw [if_neg enabled] at branch
  let t := advance v (sitePC base 73)
  refine ⟨t, _, run.append (load.1.append branch.1), branch.2, ?_⟩
  intro r hpc hn h17 h5
  unfold t v advance advanceData
  repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h5]
  exact kept r hpc hn h17


theorem enabled_counted_slot_round {p : Placement} {initial s : Machine} {base : Address}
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
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → r ≠ .x17 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → t.regs.get? r = s.regs.get? r := by
  obtain ⟨u, tr, run, atCount, kept⟩ := enabled_scan_lan_bypass entry cursor state enabled
  have hp := (kept .x20 (by decide) (by decide) (by decide) (by decide)).trans pointer
  have ht := (kept .x22 (by decide) (by decide) (by decide) (by decide)).trans totalReg
  have hb := (kept .x23 (by decide) (by decide) (by decide) (by decide)).trans bucketReg
  have hw := (kept .x18 (by decide) (by decide) (by decide) (by decide)).trans wanted
  have hc := (kept .x21 (by decide) (by decide) (by decide) (by decide)).trans countReg
  obtain ⟨t, tr', run', atNext, hp', hc', ht', hb', kept'⟩ :=
    counted_slot_round entry atCount i within total bucketCount bucket count hp ht hb hw hc
  refine ⟨t, tr ++ tr', run.append run', atNext, hp', hc', ht', hb', ?_⟩
  intro r hpc hn h5 h17 h20 h21 h22 h23
  exact (kept' r hpc hn h5 h20 h21 h22 h23).trans (kept r hpc hn h17 h5)


theorem prefix_match_enabled_round {p : Placement} {initial s : Machine} {base : Address}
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
  obtain ⟨t, tr, run, atNext, hp', hc', ht', hb', kept⟩ :=
    enabled_counted_slot_round entry branch.2 i within total bucketCount bucket count hs enabled hp ht hb hw hc
  refine ⟨t, _, branch.1.append run, atNext, hp', hc', ht', hb', ?_⟩
  intro r hpc hn h5 h17 h20 h21 h22 h23
  exact (kept r hpc hn h5 h17 h20 h21 h22 h23).trans (keep r hpc hn)


theorem active_nonexcluded_to_family {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 54 s)
    (i : Nat) (within : i < slots) (excluded : Address)
    (pointer : s.regs.get? .x20 = some (slotBase p initial i))
    (excludedReg : s.regs.get? .x19 = some excluded)
    (active : (view p initial).byteAt (slotBase p initial i + 104#64) ≠ 0#8)
    (different : slotBase p initial i ≠ excluded) :
    ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧ Cursor p initial base 57 t ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → t.regs.get? r = s.regs.get? r := by
  let value := (view p initial).byteAt (slotBase p initial i + 104#64)
  let u := advanceData s (sitePC base 55) .x5 (value.zeroExtend 64)
  have first := read_slot_active entry cursor i within pointer
  have valueReg : u.regs.get? .x5 = some (value.zeroExtend 64) := written_value _ _ (by decide)
  have nz : value.zeroExtend 64 ≠ 0#64 := by
    have h : value ≠ 0#8 := active
    intro zero
    apply h
    apply BitVec.eq_of_toNat_eq
    have n := congrArg BitVec.toNat zero
    have small : value.toNat < 2^64 := Nat.lt_trans value.isLt (by decide)
    simpa [Nat.mod_eq_of_lt small] using n
  have gate := slot_active_gate entry first.2 (value.zeroExtend 64) valueReg
  rw [if_neg nz] at gate
  let v := advance u (sitePC base 56)
  have hp : v.regs.get? .x20 = some (slotBase p initial i) := by
    unfold v u advance advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact pointer
  have he : v.regs.get? .x19 = some excluded := by
    unfold v u advance advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact excludedReg
  have next := excluded_gate entry gate.2 _ _ hp he
  rw [if_neg different] at next
  let t := advance v (sitePC base 57)
  refine ⟨t, _, first.1.append (gate.1.append next.1), next.2, ?_⟩
  intro r hpc hn h5
  unfold t v u advance advanceData
  repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h5]


theorem family_match_to_prefix {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 57 s)
    (i : Nat) (within : i < slots)
    (pointer : s.regs.get? .x20 = some (slotBase p initial i))
    (candidate : s.regs.get? .x9 = some (candidateBase initial))
    (same : mappedBytes (view p initial) (slotBase p initial i + 80#64) 8 =
      mappedBytes (view p initial) (candidateBase initial + 8#64) 8) :
    ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧ Cursor p initial base 60 t ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → r ≠ .x6 → t.regs.get? r = s.regs.get? r := by
  let a := mappedBytes (view p initial) (slotBase p initial i + 80#64) 8
  let b := mappedBytes (view p initial) (candidateBase initial + 8#64) 8
  let u := advanceData s (sitePC base 58) .x5 a
  have first := read_slot_family entry cursor i within pointer
  have cp : u.regs.get? .x9 = some (candidateBase initial) :=
    written_read _ _ (by decide) (by decide) (by decide) candidate
  let v := advanceData u (sitePC base 59) .x6 b
  have second := read_scan_candidate_family entry first.2 cp
  have ha : v.regs.get? .x5 = some a :=
    written_read _ _ (by decide) (by decide) (by decide) (written_value _ _ (by decide))
  have hb : v.regs.get? .x6 = some b := written_value _ _ (by decide)
  have gate := scan_family_gate entry second.2 a b ha hb
  rw [if_pos same] at gate
  let t := advance v (sitePC base 60)
  refine ⟨t, _, first.1.append (second.1.append gate.1), gate.2, ?_⟩
  intro r hpc hn h5 h6
  unfold t v u advance advanceData
  repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h5] | rw [read_put_other _ _ _ _ h6]


theorem active_family_match_to_prefix {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 54 s)
    (i : Nat) (within : i < slots) (excluded : Address)
    (pointer : s.regs.get? .x20 = some (slotBase p initial i))
    (excludedReg : s.regs.get? .x19 = some excluded)
    (candidate : s.regs.get? .x9 = some (candidateBase initial))
    (active : (view p initial).byteAt (slotBase p initial i + 104#64) ≠ 0#8)
    (different : slotBase p initial i ≠ excluded)
    (same : mappedBytes (view p initial) (slotBase p initial i + 80#64) 8 =
      mappedBytes (view p initial) (candidateBase initial + 8#64) 8) :
    ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧ Cursor p initial base 60 t ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → r ≠ .x6 → t.regs.get? r = s.regs.get? r := by
  obtain ⟨u, tr, run, atFamily, kept⟩ := active_nonexcluded_to_family entry cursor i within excluded pointer excludedReg active different
  have hp := (kept .x20 (by decide) (by decide) (by decide)).trans pointer
  have hc := (kept .x9 (by decide) (by decide) (by decide)).trans candidate
  obtain ⟨t, tail, run', atPrefix, kept'⟩ := family_match_to_prefix entry atFamily i within hp hc same
  refine ⟨t, tr ++ tail, run.append run', atPrefix, ?_⟩
  intro r hpc hn h5 h6
  exact (kept' r hpc hn h5 h6).trans (kept r hpc hn h5)


theorem active_family_mismatch_round {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 54 s)
    (i : Nat) (within : i < slots) (count excluded : Address)
    (pointer : s.regs.get? .x20 = some (slotBase p initial i))
    (excludedReg : s.regs.get? .x19 = some excluded)
    (candidate : s.regs.get? .x9 = some (candidateBase initial))
    (countReg : s.regs.get? .x21 = some count)
    (active : (view p initial).byteAt (slotBase p initial i + 104#64) ≠ 0#8)
    (different : slotBase p initial i ≠ excluded)
    (familyDifferent : mappedBytes (view p initial) (slotBase p initial i + 80#64) 8 ≠
      mappedBytes (view p initial) (candidateBase initial + 8#64) 8) :
    ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧
      Cursor p initial base (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) t ∧
      t.regs.get? .x20 = some (slotBase p initial i + 448#64) ∧
      t.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → r ≠ .x6 → r ≠ .x20 → r ≠ .x21 → t.regs.get? r = s.regs.get? r := by
  obtain ⟨u, tr, run, atFamily, kept⟩ := active_nonexcluded_to_family entry cursor i within excluded pointer excludedReg active different
  have hp := (kept .x20 (by decide) (by decide) (by decide)).trans pointer
  have hcand := (kept .x9 (by decide) (by decide) (by decide)).trans candidate
  have hc := (kept .x21 (by decide) (by decide) (by decide)).trans countReg
  obtain ⟨t, tail, run', atNext, hp', hc', _, _, kept'⟩ := family_mismatch_round entry atFamily i within count hp hcand hc familyDifferent
  refine ⟨t, tr ++ tail, run.append run', atNext, hp', hc', ?_⟩
  intro r hpc hn h5 h6 h20 h21
  exact (kept' r hpc hn h5 h6 h20 h21).trans (kept r hpc hn h5)

end Discv5.IPFits.RISCV64
