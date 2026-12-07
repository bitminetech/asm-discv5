import Proofs.Discv5CandidateFindRISCV64Step

namespace Discv5.CandidateFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site link)
open Discv5.Bucket.RISCV64 (Placement advanceData)

structure LoopState (p : Placement) (initial : Machine) (base : Address) (site : Index) (i : Nat) (s : Machine) : Prop where
  cursor : Cursor p initial base site s
  tableReg : s.regs.get? .x9 = some (lookup initial)
  queryReg : s.regs.get? .x18 = some (needle initial)
  indexReg : s.regs.get? .x19 = some (BitVec.ofNat 64 i)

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

def allocationEvent (base : Address) : Event := .caller (observe base (siteAt 0) 0)

def prepareTrace (s : Machine) (base : Address) : List Event :=
  [allocationEvent base] ++ spillTrace s base 13 ++ [callerEvent base 14, callerEvent base 15, callerEvent base 16]

theorem prepare {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ t, Replay base (link s) s (prepareTrace s base) t ∧ LoopState p s base 17 0 t := by
  let u := pushState p s base 13
  have first : Cursor p s base 14 u :=
    ⟨push_pc p s base 13, prologue_frame entry 13 (by decide), push_sp p s base 13, push_mem p s base 13⟩
  have x10 : u.regs.get? .x10 = some (lookup s) :=
    (push_keeps p s base 13 .x10 (by decide) (by decide) (by decide)).trans entry.leftReg
  have x11 : u.regs.get? .x11 = some (needle s) :=
    (push_keeps p s base 13 .x11 (by decide) (by decide) (by decide)).trans entry.rightReg
  let v := advanceData u (sitePC base 15) .x9 (lookup s)
  have p14 : Replay base (link s) u [callerEvent base 14] v ∧ Cursor p s base 15 v :=
    first.written entry .x9 (lookup s) rfl (by decide) (by decide) rfl 0 rfl (by
      let ready := put u .nextPC (sitePC base 15)
      have h := prepared_read (sitePC base 15) (by decide : Register.x10 ≠ .nextPC) x10
      have rd : (rX_bits (.Regidx 10)).run ready = .ok (lookup s) ready := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x10 _ h]
      change (execute_RTYPE (.Regidx 10) (.Regidx 0) (.Regidx 9) .ADD).run ready = _
      simp only [execute_RTYPE, run_bind, run_pure, rd,
        show (rX_bits (.Regidx 0)).run ready = .ok 0#64 ready from rfl, BitVec.zero_add]
      rfl)
  let w := advanceData v (sitePC base 16) .x18 (needle s)
  have p15 : Replay base (link s) v [callerEvent base 15] w ∧ Cursor p s base 16 w :=
    p14.2.written entry .x18 (needle s) rfl (by decide) (by decide) rfl 0 rfl (by
      let ready := put v .nextPC (sitePC base 16)
      have keep := written_read (dst := .x9) (sitePC base 15) (lookup s) (by decide) (by decide) (by decide) x11
      have h := prepared_read (sitePC base 16) (by decide : Register.x11 ≠ .nextPC) keep
      have rd : (rX_bits (.Regidx 11)).run ready = .ok (needle s) ready := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x11 _ h]
      change (execute_RTYPE (.Regidx 11) (.Regidx 0) (.Regidx 18) .ADD).run ready = _
      simp only [execute_RTYPE, run_bind, run_pure, rd,
        show (rX_bits (.Regidx 0)).run ready = .ok 0#64 ready from rfl, BitVec.zero_add]
      rfl)
  have p16 := p15.2.written (j := 17) entry .x19 0#64 rfl (by decide) (by decide) rfl 0 rfl rfl
  have x9 : v.regs.get? .x9 = some (lookup s) := written_value _ _ (by decide)
  have x9w : w.regs.get? .x9 = some (lookup s) :=
    written_read _ _ (by decide) (by decide) (by decide) x9
  have x18 : w.regs.get? .x18 = some (needle s) := written_value _ _ (by decide)
  exact ⟨_, ((allocate_stack entry).append (spill_path entry 13 (by decide))).append
    (p14.1.append (p15.1.append p16.1)), p16.2,
    written_read _ _ (by decide : Register.x9 ≠ .PC) (by decide) (by decide) x9w,
    written_read _ _ (by decide : Register.x18 ≠ .PC) (by decide) (by decide) x18,
    written_value _ _ (by decide)⟩

end Discv5.CandidateFind.RISCV64
