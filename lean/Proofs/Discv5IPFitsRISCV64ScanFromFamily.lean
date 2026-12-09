import Proofs.Discv5IPFitsRISCV64Select
import Proofs.Discv5IPFitsRISCV64ScanExit

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
namespace Discv5.IPFits.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

theorem family_scan_exit {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (excluded bucket : Address) (cursor : Cursor p initial base 38 s)
    (state : s.regs.get? .x25 = some (stateBase p initial))
    (family : s.regs.get? .x5 = some (candidate p initial).family)
    (excludedReg : s.regs.get? .x19 = some excluded)
    (candidateReg : s.regs.get? .x9 = some (candidateBase initial))
    (wanted : s.regs.get? .x18 = some bucket) :
    ∃ t trace, Replay base (returnPC initial) s trace t ∧ Frame p initial t ∧
      t.regs.get? .PC = some (returnPC initial) ∧
      t.regs.get? .x10 = some (if within (policy p initial) (referenceCounts p initial excluded bucket) then 1#64 else 0#64) ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr t i = Discv5.Bucket.RISCV64.savedGpr initial i) := by
  obtain ⟨u, selectTrace, plen, selectRun, selectCursor, prefixReg, prefixEq, kept⟩ := select_prefix entry cursor state family
  have us : u.regs.get? .x25 = some (stateBase p initial) := (kept .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans state
  have ue : u.regs.get? .x19 = some excluded := (kept .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans excludedReg
  have uc : u.regs.get? .x9 = some (candidateBase initial) := (kept .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans candidateReg
  have uw : u.regs.get? .x18 = some bucket := (kept .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans wanted
  obtain ⟨v, setupTrace, setupRun, setupCursor, slot, count, total, sub, prefixKept, setupKept⟩ := scan_setup entry selectCursor us
  have vs : v.regs.get? .x25 = some (stateBase p initial) := (setupKept .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans us
  have ve : v.regs.get? .x19 = some excluded := (setupKept .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ue
  have vc : v.regs.get? .x9 = some (candidateBase initial) := (setupKept .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans uc
  have vw : v.regs.get? .x18 = some bucket := (setupKept .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans uw
  have bits : plen.toNat ≤ 128 := prefixEq ▸ entry.prefixFits
  obtain ⟨t, tail, exit, frame, pc, value, sp, saved⟩ := scan_reference_exit entry plen excluded bucket bits prefixEq setupCursor slot ve vc (prefixKept.trans prefixReg) vs vw count total sub
  exact ⟨t, _, selectRun.toReplay.append (setupRun.toReplay.append exit), frame, pc, value, sp, saved⟩


theorem candidate_scan_exit {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (excluded bucket : Address) (cursor : Cursor p initial base 37 s)
    (state : s.regs.get? .x25 = some (stateBase p initial))
    (excludedReg : s.regs.get? .x19 = some excluded)
    (candidateReg : s.regs.get? .x9 = some (candidateBase initial))
    (wanted : s.regs.get? .x18 = some bucket) :
    ∃ t trace, Replay base (returnPC initial) s trace t ∧ Frame p initial t ∧
      t.regs.get? .PC = some (returnPC initial) ∧
      t.regs.get? .x10 = some (if within (policy p initial) (referenceCounts p initial excluded bucket) then 1#64 else 0#64) ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr t i = Discv5.Bucket.RISCV64.savedGpr initial i) := by
  let value := mappedBytes (Discv5.Bucket.RISCV64.view p initial) (candidateBase initial + (8 : BitVec 12).signExtend 64) 8
  let u := advanceData s (sitePC base 38) .x5 value
  have first := read_candidate_family entry cursor candidateReg
  have eq : value = (candidate p initial).family := rfl
  have us : u.regs.get? .x25 = some (stateBase p initial) := written_read _ _ (by decide) (by decide) (by decide) state
  have ue : u.regs.get? .x19 = some excluded := written_read _ _ (by decide) (by decide) (by decide) excludedReg
  have uc : u.regs.get? .x9 = some (candidateBase initial) := written_read _ _ (by decide) (by decide) (by decide) candidateReg
  have uw : u.regs.get? .x18 = some bucket := written_read _ _ (by decide) (by decide) (by decide) wanted
  have uf : u.regs.get? .x5 = some (candidate p initial).family := by rw [← eq]; exact written_value _ _ (by decide)
  obtain ⟨t, tail, exit, frame, pc, result, sp, saved⟩ := family_scan_exit entry excluded bucket first.2 us uf ue uc uw
  exact ⟨t, _, first.1.toReplay.append exit, frame, pc, result, sp, saved⟩

end Discv5.IPFits.RISCV64
