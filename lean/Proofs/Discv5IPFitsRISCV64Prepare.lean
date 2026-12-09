import Proofs.Discv5IPFitsRISCV64Step

namespace Discv5.IPFits.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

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

theorem prepared_cursor {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    Cursor p s base 14 (pushState p s base 13) := by
  refine ⟨push_pc p s base 13, prologue_frame entry 13 (by decide), push_sp p s base 13, ?_⟩
  intro i hi a ha
  rw [push_mem]

theorem save_arguments {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ t trace, BodyReplay base (returnPC s) (pushState p s base 13) trace t ∧ Cursor p s base 18 t ∧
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
  refine ⟨y, _, p14.1.append (p15.1.append (p16.1.append p17.1)), p17.2, ?_, ?_, ?_, ?_⟩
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

end Discv5.IPFits.RISCV64
