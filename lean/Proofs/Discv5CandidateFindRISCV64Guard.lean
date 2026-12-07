import Proofs.Discv5CandidateFindRISCV64Data

namespace Discv5.CandidateFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view advance advanceData put_replace)

private theorem load_execution {s : Machine} {v : Address}
    (grant : (vmem_read (.Regidx 9) 48#64 8 (.Load .Data) false false false).run s = .ok (.Ok v) s) :
    (execute_LOAD 48 (.Regidx 9) (.Regidx 5) false 8).run s =
      .ok (.Retire_Success ()) (put s .x5 v) := by
  have checkWidth : ((LeanRV64D.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind]
  erw [checkWidth]
  dsimp only
  erw [grant]
  dsimp only
  simp only [run_bind, RETIRE_SUCCESS]
  erw [show extend_value false v = v from BitVec.signExtend_eq v]
  rfl

def guardTrace (s : Machine) (base : Address) : List Event :=
  [callerEvent base 17 (countAddress s), callerEvent base 18]

theorem guard {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (start : LoopState p initial base 17 i s) (within : i ≤ count p initial) :
    ∃ t, Replay base (link initial) s (guardTrace initial base) t ∧
      LoopState p initial base (if i < count p initial then 19 else 32) i t := by
  let n : Address := mappedBytes (view p initial) (countAddress initial) 8
  let u := advanceData s (sitePC base 18) .x5 n
  have obs : effectiveAddress s (siteAt 17) = countAddress initial := by
    change (s.regs.get? .x9).getD 0 + 48#64 = _
    rw [start.tableReg]
    rfl
  have p17 : Replay base (link initial) s [callerEvent base 17 (countAddress initial)] u ∧
      Cursor p initial base 18 u :=
    start.cursor.written entry .x5 n rfl (by decide) (by decide) rfl _ obs (by
      let ready := put s .nextPC (sitePC base 18)
      have frame := start.cursor.frame.put .nextPC (sitePC base 18) rfl
      exact load_execution (load_count_word entry frame (prepared_read _ (by decide) start.tableReg)))
  have index : u.regs.get? .x19 = some (BitVec.ofNat 64 i) := written_read _ _ (by decide) (by decide) (by decide) start.indexReg
  have table : u.regs.get? .x9 = some (lookup initial) := written_read _ _ (by decide) (by decide) (by decide) start.tableReg
  have query : u.regs.get? .x18 = some (needle initial) := written_read _ _ (by decide) (by decide) (by decide) start.queryReg
  let ready := put u .nextPC (fallPC base 18)
  have live := p17.2.frame.put .nextPC (fallPC base 18) rfl
  have l : (rX_bits (.Regidx 19#5)).run ready = .ok (BitVec.ofNat 64 i) ready := by
    have h := prepared_read (fallPC base 18) (by decide : Register.x19 ≠ .nextPC) index
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x19 _ h]
  have r : (rX_bits (.Regidx 5#5)).run ready = .ok n ready := by
    have h : ready.regs.get? .x5 = some n := prepared_read _ (by decide) (written_value (r := .x5) _ _ (by decide))
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x5 _ h]
  have iNat : (BitVec.ofNat 64 i).toNat = i := by
    have small : i < 2^64 := Nat.lt_of_le_of_lt within n.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  have order : zopz0zKzJ_u (BitVec.ofNat 64 i) n = decide (n.toNat ≤ i) := by
    apply Bool.eq_iff_iff.mpr
    simp [zopz0zKzJ_u, Sail.BitVec.toNatInt, iNat]
  have dest := jump_eq base 18 32 40#64 (by decide)
  have taken : (execute_BTYPE 40 (.Regidx 5#5) (.Regidx 19#5) .BGEU).run ready =
      .ok (.Retire_Success ()) (if n.toNat ≤ i then put ready .nextPC (sitePC base 32) else ready) := by
    simp only [execute_BTYPE, run_bind, l, r, order, run_pure]
    by_cases take : n.toNat ≤ i
    · have pc : ready.regs.get? .PC = some (sitePC base 18) := prepared_read _ (by decide) p17.2.pc
      have allowed := permit_jump ready _ (site_even entry 32) (entry.platform.profile ready live.stable).1
      simp only [take, decide_true, if_true, run_read ready .PC _ pc, run_bind]
      change (jump_to (sitePC base 18 + 40#64)).run ready = _
      rw [dest]
      exact allowed
    · simp [take, RETIRE_SUCCESS]
  by_cases visit : i < count p initial
  · rw [if_pos visit]
    have e : (executeScalar (siteAt 18).scalar).run ready =
        .ok (.Retire_Success ()) (put u .nextPC (sitePC base 19)) := by
      have no : ¬ n.toNat ≤ i := by change i < n.toNat at visit; omega
      change (execute_BTYPE 40 (.Regidx 5#5) (.Regidx 19#5) .BGEU).run ready = _
      rw [taken, if_neg no]
      change EStateM.Result.ok (ExecutionResult.Retire_Success ()) (put u .nextPC (fallPC base 18)) = _
      rw [fall_eq base 18 19 rfl]
    have p18 := p17.2.branch (j := 19) entry rfl e
    exact ⟨_, p17.1.append p18.1, p18.2, advanced_read _ (by decide) (by decide) table,
      advanced_read _ (by decide) (by decide) query, advanced_read _ (by decide) (by decide) index⟩
  · rw [if_neg visit]
    have e : (executeScalar (siteAt 18).scalar).run ready =
        .ok (.Retire_Success ()) (put u .nextPC (sitePC base 32)) := by
      have yes : n.toNat ≤ i := by change ¬ i < n.toNat at visit; omega
      change (execute_BTYPE 40 (.Regidx 5#5) (.Regidx 19#5) .BGEU).run ready = _
      rw [taken, if_pos yes]
      exact congrArg (EStateM.Result.ok (ExecutionResult.Retire_Success ())) (put_replace _ _ _ _)
    have p18 := p17.2.branch (j := 32) entry rfl e
    exact ⟨_, p17.1.append p18.1, p18.2, advanced_read _ (by decide) (by decide) table,
      advanced_read _ (by decide) (by decide) query, advanced_read _ (by decide) (by decide) index⟩

end Discv5.CandidateFind.RISCV64
