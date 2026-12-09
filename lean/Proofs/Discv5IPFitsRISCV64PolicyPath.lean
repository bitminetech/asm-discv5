import Proofs.Discv5IPFitsRISCV64LANPath

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
namespace Discv5.IPFits.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

theorem limits_or_zero (a b : Address) : a ||| b = 0#64 ↔ a = 0#64 ∧ b = 0#64 := by exact BitVec.or_eq_zero_iff

theorem policy_path_exit {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (excluded bucket : Address) (cursor : Cursor p initial base 19 s)
    (state : s.regs.get? .x25 = some (stateBase p initial))
    (excludedReg : s.regs.get? .x19 = some excluded)
    (candidateReg : s.regs.get? .x9 = some (candidateBase initial))
    (wanted : s.regs.get? .x18 = some bucket) :
    ∃ t trace, Replay base (returnPC initial) s trace t ∧ Frame p initial t ∧
      t.regs.get? .PC = some (returnPC initial) ∧
      t.regs.get? .x10 = some (if (policy p initial).bypass (candidate p initial) ||
        within (policy p initial) (referenceCounts p initial excluded bucket) then 1#64 else 0#64) ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr t i = Discv5.Bucket.RISCV64.savedGpr initial i) := by
  let a := mappedBytes (view p initial) ((policyLoan p initial).base + (0 : BitVec 12).signExtend 64) 8
  let b := mappedBytes (view p initial) ((stateBase p initial + 0x810#64) + (0 : BitVec 12).signExtend 64) 8
  have aa : a = (policy p initial).bucketLimit := by
    unfold a
    rw [show (policyLoan p initial).base + (0 : BitVec 12).signExtend 64 = (policyLoan p initial).base from BitVec.add_zero _]
    rfl
  have bb : b = (policy p initial).tableLimit := by
    unfold b
    rw [show (stateBase p initial + 0x810#64) + (0 : BitVec 12).signExtend 64 = stateBase p initial + 0x810#64 from BitVec.add_zero _]
    rfl
  by_cases zero : a ||| b = 0#64
  · obtain ⟨t, trace, run, frame, pc, result, sp, saved⟩ := disabled_policy_path entry cursor state zero
    have both := (limits_or_zero a b).mp zero
    rw [aa] at both
    rw [bb] at both
    refine ⟨t, _, run.toReplay, frame, pc, ?_, sp, saved⟩
    simpa [Policy.bypass, both.1, both.2] using result
  · obtain ⟨u, trU, runU, curU, ptrU, stateU, keptU⟩ := policy_address entry cursor state
    let v := advanceData u (sitePC base 23) .x5 a
    have stepV := read_policy_first entry curU ptrU
    have stateV : v.regs.get? .x25 = some (stateBase p initial) := written_read _ _ (by decide) (by decide) (by decide) stateU
    obtain ⟨w, trW, runW, curW, ptrW, firstW, keptW⟩ := policy_second_address entry stepV.2 stateV
    let x := advanceData w (sitePC base 27) .x6 b
    have stepX := read_policy_second entry curW ptrW
    have firstX : x.regs.get? .x5 = some a := written_read _ _ (by decide) (by decide) (by decide) (firstW.trans (written_value _ _ (by decide)))
    let y := advanceData x (sitePC base 28) .x5 (a ||| b)
    have stepY := combine_limits entry stepX.2 a b firstX (written_value _ _ (by decide))
    have gate := policy_gate entry stepY.2 (a ||| b) (written_value _ _ (by decide))
    rw [if_neg zero] at gate
    let z := advance y (sitePC base 29)
    have preserved (r : Register) (hpc : r ≠ .PC) (hn : r ≠ .nextPC) (h17 : r ≠ .x17) (h5 : r ≠ .x5) (h6 : r ≠ .x6) : z.regs.get? r = s.regs.get? r := by
      unfold z y x advance advanceData
      repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h5] | rw [read_put_other _ _ _ _ h6]
      rw [keptW r hpc hn h17]
      unfold advanceData
      repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h5]
      exact keptU r hpc hn h17
    have zs : z.regs.get? .x25 = some (stateBase p initial) := (preserved .x25 (by decide) (by decide) (by decide) (by decide) (by decide)).trans state
    have ze : z.regs.get? .x19 = some excluded := (preserved .x19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans excludedReg
    have zc : z.regs.get? .x9 = some (candidateBase initial) := (preserved .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans candidateReg
    have zw : z.regs.get? .x18 = some bucket := (preserved .x18 (by decide) (by decide) (by decide) (by decide) (by decide)).trans wanted
    obtain ⟨t, trace, rest, frame, pc, result, sp, saved⟩ := lan_policy_exit entry excluded bucket gate.2 zs ze zc zw
    refine ⟨t, _, runU.toReplay.append (stepV.1.toReplay.append (runW.toReplay.append (stepX.1.toReplay.append (stepY.1.toReplay.append (gate.1.toReplay.append rest))))), frame, pc, ?_, sp, saved⟩
    have notBoth : ¬ ((policy p initial).bucketLimit = 0#64 ∧ (policy p initial).tableLimit = 0#64) := by
      intro h
      apply zero
      apply (limits_or_zero a b).mpr
      exact ⟨aa.trans h.1, bb.trans h.2⟩
    by_cases htable : (policy p initial).tableLimit = 0#64
    · have hbucket : (policy p initial).bucketLimit ≠ 0#64 := by intro h; exact notBoth ⟨h, htable⟩
      simpa [Policy.bypass, htable, hbucket] using result
    · simpa [Policy.bypass, htable] using result

end Discv5.IPFits.RISCV64
