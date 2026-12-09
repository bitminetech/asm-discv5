import Proofs.Discv5IPFitsRISCV64Family

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

namespace Discv5.IPFits.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

theorem scan_setup {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 48 s)
    (state : s.regs.get? .x25 = some (stateBase p initial)) :
    ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧ Cursor p initial base 54 t ∧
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
  refine ⟨z, _, one.1.append (two.1.append (three.1.append (four.1.append (five.1.append six.1)))), six.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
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

end Discv5.IPFits.RISCV64
