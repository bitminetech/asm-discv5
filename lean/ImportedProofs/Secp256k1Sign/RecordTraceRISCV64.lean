import ImportedProofs.Secp256k1Sign.RecordStartRISCV64

namespace Discv5.RecordBuild.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.Reseed.RISCV64 (fetchGranules)

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

def scalarTrace (s : CPU) : List Instruction → List Access
  | [] => []
  | i :: tail => fetchGranules s.pc i.bytes ++ i.op.accesses s ++ scalarTrace (i.step s) tail

theorem scalar_observations {block : List Site} {ops : List Instruction} (s : CPU)
    (projected : block.map (fun site => aesInstruction (site.encoding.width, site.instr)) =
      ops.map (some ∘ ordinary))
    (widths : block.map (·.encoding.width) = ops.map (·.bytes)) :
    wrapperObservations s block = scalarTrace s ops := by
  induction block generalizing s ops with
  | nil =>
    cases ops with
    | nil => rfl
    | cons => contradiction
  | cons site rest ih =>
    cases ops with
    | nil => contradiction
    | cons i tail =>
      simp only [List.map_cons, List.cons.injEq, Function.comp_apply] at projected widths
      simp only [wrapperObservations, projected.1, scalarTrace]
      rw [ih ((ordinary i).step s) projected.2 widths.2, widths.1]
      rfl

theorem entry_observations (s : CPU) (linked : LinkLayout) :
    wrapperObservations s (entryPrefix linked) = scalarTrace s opening := by
  refine scalar_observations s (entry_projection linked) ?_
  cases linked <;> decide +kernel

theorem opening_public (s t : CPU) (pc : s.pc = t.pc) (stack : s.reg 2 = t.reg 2)
    (state : s.reg 10 = t.reg 10) :
    scalarTrace s opening = scalarTrace t opening := by
  simp (config := {decide := true}) [CPU.reg] at stack state
  simp (config := {decide := true}) [scalarTrace, opening, prefixOps, savedRegs, Instruction.step,
    Op.accesses, CPU.advance, CPU.put, CPU.reg, CPU.write, pc, stack, state]

theorem entry_public {s t : CPU} (linked : LinkLayout)
    (pc : s.pc = t.pc) (stack : s.reg 2 = t.reg 2) (state : s.reg 10 = t.reg 10) :
    wrapperObservations s (entryPrefix linked) ++ fetches .sequence linked (linkedAddress linked) =
      wrapperObservations t (entryPrefix linked) ++ fetches .sequence linked (linkedAddress linked) := by
  rw [entry_observations, entry_observations, opening_public s t pc stack state]

end Discv5.RecordBuild.RISCV64
