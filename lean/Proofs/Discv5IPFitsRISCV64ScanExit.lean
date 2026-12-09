import Proofs.Discv5IPFitsRISCV64Scan
import Proofs.Discv5IPFitsRISCV64LimitsPath

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

namespace Discv5.IPFits.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

theorem limits_reference (p : Placement) (initial : Machine) (excluded bucket : Address) :
    (acceptsLimit (policy p initial).tableLimit (BitVec.ofNat 64 (referenceCounts p initial excluded bucket).1) &&
     acceptsLimit (policy p initial).bucketLimit (BitVec.ofNat 64 (referenceCounts p initial excluded bucket).2)) =
     within (policy p initial) (referenceCounts p initial excluded bucket) := by
  unfold acceptsLimit within
  rw [(reference_count_toNat p initial excluded bucket).1, (reference_count_toNat p initial excluded bucket).2]
  rfl

theorem scan_reference_exit {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (plen excluded bucket : Address) (bits : plen.toNat ≤ 128)
    (hprefix : (policy p initial).prefix (candidate p initial) = plen.toNat)
    (cursor : Cursor p initial base 54 s)
    (slotReg : s.regs.get? .x20 = some (tableBase p initial)) (excludedReg : s.regs.get? .x19 = some excluded)
    (candidateReg : s.regs.get? .x9 = some (candidateBase initial)) (prefixReg : s.regs.get? .x24 = some plen)
    (state : s.regs.get? .x25 = some (stateBase p initial)) (wanted : s.regs.get? .x18 = some bucket)
    (countReg : s.regs.get? .x21 = some 442#64) (totalReg : s.regs.get? .x22 = some 0#64)
    (bucketReg : s.regs.get? .x23 = some 0#64) :
    ∃ t trace, Replay base (returnPC initial) s trace t ∧ Frame p initial t ∧
      t.regs.get? .PC = some (returnPC initial) ∧
      t.regs.get? .x10 = some (if within (policy p initial) (referenceCounts p initial excluded bucket) then 1#64 else 0#64) ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr t i = Discv5.Bucket.RISCV64.savedGpr initial i) := by
  obtain ⟨u, scanTrace, scanRun, scanCursor, total, sub, kept⟩ :=
    scan_reference_loop entry plen excluded bucket bits hprefix cursor slotReg excludedReg candidateReg prefixReg state wanted countReg totalReg bucketReg
  have us : u.regs.get? .x25 = some (stateBase p initial) := (kept .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans state
  obtain ⟨t, exitTrace, exitRun, frame, pc, value, sp, saved⟩ := limits_exit entry scanCursor us _ _ total sub
  refine ⟨t, _, scanRun.append exitRun.toReplay, frame, pc, ?_, sp, saved⟩
  simpa only [limits_reference] using value

end Discv5.IPFits.RISCV64
