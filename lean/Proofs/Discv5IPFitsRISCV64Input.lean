import Proofs.Discv5IPFitsRISCV64Prepare

namespace Discv5.IPFits.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.IPLAN.RISCV64 (word_vmem_from_RAM)

theorem address_span {r : Region} {off width : Nat} (valid : r.Valid) (fits : off + width ≤ r.size) :
    Span r (r.base + BitVec.ofNat 64 off) width := by
  intro i hi
  unfold Region.Valid at valid
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  simp only [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show off + i < 2^64 by omega),
    Nat.mod_eq_of_lt (show r.base.toNat + (off + i) < 2^64 by omega)]
  omega

theorem mapped_congr (p q : LinuxMapping) (a : Address) (n : Nat)
    (same : ∀ j < n, p.byteAt (a + BitVec.ofNat 64 j) = q.byteAt (a + BitVec.ofNat 64 j)) :
    mappedBytes p a n = mappedBytes q a n := by
  match n with
  | 0 => rfl
  | 1 =>
    simpa using same 0 (by decide)
  | n + 2 =>
    have left := same 0 (by omega)
    have rest : ∀ j < n + 1, p.byteAt (a + 1#64 + BitVec.ofNat 64 j) =
        q.byteAt (a + 1#64 + BitVec.ofNat 64 j) := by
      intro j visit
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact same (1 + j) (by omega)
    have agree := mapped_congr p q (a + 1#64) (n + 1) rest
    simp only [mappedBytes, agree]
    rw [BitVec.add_zero] at left
    rw [left]

theorem input_unchanged {p : Placement} {s t : Machine} {base : Address} (entry : Entry p s base)
    (frame : Frame p s t) {addr : Address} (inside : InputData p s addr) :
    (view p t).byteAt addr = (view p s).byteAt addr := by
  have same := frame.outside (p.physical addr) (fun ⟨loan, granted, eq⟩ =>
    entry.platform.disjoint addr loan (.inr inside) granted eq)
  exact congrArg (fun o : Option (BitVec 8) => o.getD 0) same

theorem context_span {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    Span (contextLoan s) (context s) 8 := by
  have valid : (contextLoan s).Valid := by
    change (context s).toNat + 8 ≤ 2^64
    unfold context
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 8 < 2^64),
      Nat.mod_eq_of_lt (by have h := entry.contextValid; omega)]
    have h := entry.contextValid
    omega
  have span := address_span valid (off := 0) (width := 8) (by change 0 + 8 ≤ 8; decide)
  simpa [contextLoan] using span

theorem context_aligned {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (context s).toNat % 8 = 0 := by
  have nat : (context s).toNat = ((s.regs.get? .x10).getD 0).toNat + 8 := by
    unfold context
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 8 < 2^64),
      Nat.mod_eq_of_lt (by have h := entry.contextValid; omega)]
  rw [nat]
  have h := entry.contextAligned
  omega

theorem context_unchanged {p : Placement} {s t : Machine} {base : Address} (entry : Entry p s base)
    (frame : Frame p s t) : mappedBytes (view p t) (context s) 8 = stateBase p s := by
  apply mapped_congr
  intro i hi
  exact input_unchanged entry frame (.inl (context_span entry i hi))

theorem policy_nat {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (policyLoan p s).base.toNat = (stateBase p s).toNat + 0x808 := by
  have valid := entry.tableValid
  unfold policyLoan
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 0x808 < 2^64),
    Nat.mod_eq_of_lt (by unfold slots stride at valid; omega)]

theorem policy_valid {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (policyLoan p s).Valid := by
  change (policyLoan p s).base.toNat + 40 ≤ 2^64
  rw [policy_nat entry]
  have h := entry.tableValid
  unfold slots stride at h
  omega

theorem policy_span {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (off : Nat) (fit : off + 8 ≤ 40) :
    Span (policyLoan p s) ((policyLoan p s).base + BitVec.ofNat 64 off) 8 :=
  address_span (policy_valid entry) fit

theorem policy_aligned {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (off : Nat) (fit : off + 8 ≤ 40) (multiple : off % 8 = 0) :
    (((policyLoan p s).base + BitVec.ofNat 64 off).toNat % 8) = 0 := by
  have valid := policy_valid entry
  change (policyLoan p s).base.toNat + 40 ≤ 2^64 at valid
  have nat : ((policyLoan p s).base + BitVec.ofNat 64 off).toNat = (policyLoan p s).base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  rw [nat, policy_nat entry]
  have align := entry.stateAligned
  omega

theorem policy_unchanged {p : Placement} {s t : Machine} {base : Address} (entry : Entry p s base)
    (frame : Frame p s t) (off : Nat) (fit : off + 8 ≤ 40) :
    mappedBytes (view p t) ((policyLoan p s).base + BitVec.ofNat 64 off) 8 =
      mappedBytes (view p s) ((policyLoan p s).base + BitVec.ofNat 64 off) 8 := by
  apply mapped_congr
  intro i hi
  exact input_unchanged entry frame (.inr (.inr (.inl (policy_span entry off fit i hi))))

theorem load_input_word {p : Placement} {initial s : Machine} {base : Address} (entry : Entry p initial base)
    (frame : Frame p initial s) (src : regidx) (pointer off : Address)
    (reg : (rX_bits src).run s = .ok pointer s)
    (span : ∀ i < 8, InputData p initial (pointer + off + BitVec.ofNat 64 i))
    (aligned : (pointer + off).toNat % 8 = 0) :
    (vmem_read src off 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes (view p s) (pointer + off) 8)) s := by
  have first : InputData p initial (pointer + off) := by simpa using span 0 (by decide)
  have addr : (get_transformed_data_addr src off (.Load .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr (pointer + off))) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, reg,
      entry.platform.readAddress s frame.stable _ (.inl first)]
  obtain ⟨status, mode, atStatus, mprv, translation⟩ := entry.platform.dataProfile s frame.stable
  have user := (frame.stable.1.registers .cur_privilege rfl).trans entry.platform.user
  have ram := (entry.platform.inputRam s frame.stable _ 8 (.inr rfl) aligned span).ordinary
  have value := word_vmem_from_RAM status mode atStatus mprv user translation ram aligned
  simp only [EStateM.run] at addr value
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, addr, value]

theorem execute_input_load {s t : Machine} (imm : BitVec 12) (src dst : regidx) (value : Address)
    (grant : (vmem_read src (imm.signExtend 64) 8 (.Load .Data) false false false).run s =
      .ok (.Ok value) s)
    (written : (wX_bits dst value).run s = .ok () t) :
    (executeScalar (.LOAD (imm, src, dst, false, 8))).run s = .ok (.Retire_Success ()) t := by
  have checkWidth : ((LeanRV64D.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [executeScalar, Discv5.Bucket.RISCV64.executeScalar, Discv5.LogDistance.RISCV64.executeScalar, execute_LOAD, run_bind,
    show sign_extend (m := 64) imm = imm.signExtend 64 from rfl]
  erw [checkWidth]
  dsimp only
  erw [grant]
  dsimp only
  simp only [run_bind, RETIRE_SUCCESS]
  erw [show extend_value false value = value from BitVec.signExtend_eq value, written]
  rfl

theorem read_context {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 18 s)
    (pointer : s.regs.get? .x26 = initial.regs.get? .x10) :
    let t := advanceData s (sitePC base 19) .x25 (stateBase p initial)
    BodyReplay base (returnPC initial) s [callerEvent base 18 (context initial)] t ∧
      Cursor p initial base 19 t := by
  let scratch := ((initial.regs.get? .x10).getD 0)
  let ready := put s .nextPC (sitePC base 19)
  have h : ready.regs.get? .x26 = some scratch :=
    prepared_read _ (by decide) (pointer.trans entry.contextReg)
  have read : (rX_bits (.Regidx 26)).run ready = .ok scratch ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x26 _ h]
  have frame := cursor.frame.put .nextPC (sitePC base 19) rfl
  have span : ∀ i < 8, InputData p initial (scratch + (8 : BitVec 12).signExtend 64 + BitVec.ofNat 64 i) := by
    intro i hi
    exact .inl (context_span entry i hi)
  have grant := load_input_word entry frame (.Regidx 26) scratch ((8 : BitVec 12).signExtend 64)
    read span (context_aligned entry)
  change (vmem_read (.Regidx 26) ((8 : BitVec 12).signExtend 64) 8 (.Load .Data) false false false).run ready =
    .ok (.Ok (mappedBytes (view p ready) (context initial) 8)) ready at grant
  rw [context_unchanged entry frame] at grant
  have effect := execute_input_load 8 (.Regidx 26) (.Regidx 25) (stateBase p initial) grant (by rfl)
  have observed : effectiveAddress s (siteAt 18) = context initial := by
    change ((s.regs.get? .x26).getD 0) + 8#64 = context initial
    rw [pointer]
    rfl
  exact cursor.written entry .x25 (stateBase p initial) rfl (by decide) (by decide) rfl _ observed effect

end Discv5.IPFits.RISCV64
