import Proofs.Discv5IPFitsRISCV64PolicyPath

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
namespace Discv5.IPFits.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

theorem function_run {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ t trace, Replay base (returnPC s) s trace t ∧ Frame p s t ∧
      t.regs.get? .PC = some (returnPC s) ∧ t.regs.get? .x10 = some (result p s) ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr t i = Discv5.Bucket.RISCV64.savedGpr s i) := by
  obtain ⟨u, tr, run, cursor, context, candidate, wanted, excluded⟩ := save_arguments entry
  let v := advanceData u (sitePC base 19) .x25 (stateBase p s)
  have load := read_context entry cursor context
  have stateV : v.regs.get? .x25 = some (stateBase p s) := written_value _ _ (by decide)
  have candidateV : v.regs.get? .x9 = some (candidateBase s) := written_read _ _ (by decide) (by decide) (by decide) (candidate.trans entry.candidateReg)
  have wantedV : v.regs.get? .x18 = some ((s.regs.get? .x12).getD 0) := written_read _ _ (by decide) (by decide) (by decide) (wanted.trans entry.bucketReg)
  have excludedV : v.regs.get? .x19 = some ((s.regs.get? .x13).getD 0) := written_read _ _ (by decide) (by decide) (by decide) (excluded.trans entry.excludeReg)
  obtain ⟨t, tail, rest, frame, pc, value, sp, saved⟩ := policy_path_exit entry _ _ load.2 stateV excludedV candidateV wantedV
  refine ⟨t, _, (entry_path entry).toReplay.append (run.toReplay.append (load.1.toReplay.append rest)), frame, pc, ?_, sp, saved⟩
  exact value

end Discv5.IPFits.RISCV64
