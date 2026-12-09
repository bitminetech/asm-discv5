import Proofs.Discv5IPFitsRISCV64ScanFromFamily

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
namespace Discv5.IPFits.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

theorem lan_policy_exit {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (excluded bucket : Address) (cursor : Cursor p initial base 29 s)
    (state : s.regs.get? .x25 = some (stateBase p initial))
    (excludedReg : s.regs.get? .x19 = some excluded)
    (candidateReg : s.regs.get? .x9 = some (candidateBase initial))
    (wanted : s.regs.get? .x18 = some bucket) :
    ∃ t trace, Replay base (returnPC initial) s trace t ∧ Frame p initial t ∧
      t.regs.get? .PC = some (returnPC initial) ∧
      t.regs.get? .x10 = some (if (!(policy p initial).limitLAN && (candidate p initial).isLAN) ||
        within (policy p initial) (referenceCounts p initial excluded bucket) then 1#64 else 0#64) ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr t i = Discv5.Bucket.RISCV64.savedGpr initial i) := by
  obtain ⟨u, tr, run, atLoad, ptr, _, kept⟩ := policy_lan_address entry cursor state
  let value := mappedBytes (view p initial) ((stateBase p initial + 0x828#64) + (0 : BitVec 12).signExtend 64) 8
  let v := advanceData u (sitePC base 33) .x5 value
  have load := read_policy_lan entry atLoad ptr
  have flag : (policy p initial).limitLAN = (value != 0#64) := by
    unfold value
    rw [show (stateBase p initial + 0x828#64) + (0 : BitVec 12).signExtend 64 = stateBase p initial + 0x828#64 from BitVec.add_zero _]
    rfl
  have keepV (r : Register) (hpc : r ≠ .PC) (hn : r ≠ .nextPC) (h17 : r ≠ .x17) (h5 : r ≠ .x5) : v.regs.get? r = s.regs.get? r := by
    unfold v advanceData
    repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h5]
    exact kept r hpc hn h17
  have gate := lan_policy_gate entry load.2 value (written_value _ _ (by decide))
  by_cases zero : value = 0#64
  · rw [if_pos zero] at gate
    let w := advance v (sitePC base 34)
    have keepW (r : Register) (hpc : r ≠ .PC) (hn : r ≠ .nextPC) (h17 : r ≠ .x17) (h5 : r ≠ .x5) : w.regs.get? r = s.regs.get? r := by
      unfold w advance
      repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn]
      exact keepV r hpc hn h17 h5
    have wc : w.regs.get? .x9 = some (candidateBase initial) := (keepW .x9 (by decide) (by decide) (by decide) (by decide)).trans candidateReg
    let x := advanceData w (sitePC base 35) .x10 (candidateBase initial)
    have arg := candidate_argument entry gate.2 wc
    have xc : x.regs.get? .x10 = some (candidateBase initial) := written_value _ _ (by decide)
    cases lan_result_cases (candidate p initial).family (candidate p initial).address with
    | inl nonLAN =>
      obtain ⟨y, trY, runY, curY, keepY⟩ := candidate_nonLAN_continue entry arg.2 xc nonLAN
      have ys : y.regs.get? .x25 = some (stateBase p initial) := by
        rw [keepY .x25 (by decide) (by decide)]
        exact (written_read _ _ (by decide) (by decide) (by decide) ((keepW .x25 (by decide) (by decide) (by decide) (by decide)).trans state))
      have ye : y.regs.get? .x19 = some excluded := by
        rw [keepY .x19 (by decide) (by decide)]
        exact (written_read _ _ (by decide) (by decide) (by decide) ((keepW .x19 (by decide) (by decide) (by decide) (by decide)).trans excludedReg))
      have yc : y.regs.get? .x9 = some (candidateBase initial) := by
        rw [keepY .x9 (by decide) (by decide)]
        exact written_read _ _ (by decide) (by decide) (by decide) wc
      have yw : y.regs.get? .x18 = some bucket := by
        rw [keepY .x18 (by decide) (by decide)]
        exact (written_read _ _ (by decide) (by decide) (by decide) ((keepW .x18 (by decide) (by decide) (by decide) (by decide)).trans wanted))
      obtain ⟨t, tail, exit, frame, pc, result, sp, saved⟩ := candidate_scan_exit entry excluded bucket curY ys ye yc yw
      refine ⟨t, _, run.toReplay.append (load.1.toReplay.append (gate.1.toReplay.append (arg.1.toReplay.append (runY.append exit)))), frame, pc, ?_, sp, saved⟩
      simpa [flag, zero, Endpoint.isLAN, nonLAN] using result
    | inr yesLAN =>
      have notZero : Discv5.IPLAN.reference (candidate p initial).family (candidate p initial).address ≠ 0#64 := by rw [yesLAN]; decide
      obtain ⟨t, tail, exit, frame, pc, result, sp, saved⟩ := candidate_LAN_exit entry arg.2 xc notZero
      refine ⟨t, _, run.toReplay.append (load.1.toReplay.append (gate.1.toReplay.append (arg.1.toReplay.append exit))), frame, pc, ?_, sp, saved⟩
      simpa [flag, zero, Endpoint.isLAN, yesLAN] using result
  · rw [if_neg zero] at gate
    let w := advance v (sitePC base 37)
    have keepW (r : Register) (hpc : r ≠ .PC) (hn : r ≠ .nextPC) (h17 : r ≠ .x17) (h5 : r ≠ .x5) : w.regs.get? r = s.regs.get? r := by
      unfold w advance
      repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn]
      exact keepV r hpc hn h17 h5
    have ws : w.regs.get? .x25 = some (stateBase p initial) := (keepW .x25 (by decide) (by decide) (by decide) (by decide)).trans state
    have we : w.regs.get? .x19 = some excluded := (keepW .x19 (by decide) (by decide) (by decide) (by decide)).trans excludedReg
    have wc : w.regs.get? .x9 = some (candidateBase initial) := (keepW .x9 (by decide) (by decide) (by decide) (by decide)).trans candidateReg
    have ww : w.regs.get? .x18 = some bucket := (keepW .x18 (by decide) (by decide) (by decide) (by decide)).trans wanted
    obtain ⟨t, tail, exit, frame, pc, result, sp, saved⟩ := candidate_scan_exit entry excluded bucket gate.2 ws we wc ww
    refine ⟨t, _, run.toReplay.append (load.1.toReplay.append (gate.1.toReplay.append exit)), frame, pc, ?_, sp, saved⟩
    simpa [flag, zero] using result

end Discv5.IPFits.RISCV64
