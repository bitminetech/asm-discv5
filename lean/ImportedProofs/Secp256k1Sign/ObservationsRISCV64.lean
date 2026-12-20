import ImportedProofs.Secp256k1Sign.TailRunRISCV64

namespace Discv5.IDSign.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (fetchGranules)
open Discv5.LogDistance.RISCV64 (Site)

def observations (s : CPU) : List Instruction → List Access
  | [] => []
  | step :: rest => fetchGranules s.pc step.bytes ++ step.op.accesses s ++ observations (step.step s) rest

theorem local_observations {s : CPU} {block : List Site} {operations : List Instruction}
    (listed : block.map project = operations.map some) :
    wrapperObservations s block = observations s operations := by
  induction block generalizing s operations with
  | nil =>
    cases operations with
    | nil => rfl
    | cons op tail => simp at listed
  | cons site rest ih =>
    cases operations with
    | nil => simp at listed
    | cons op tail =>
      simp only [List.map_cons, List.cons.injEq] at listed
      obtain ⟨first, remaining⟩ := listed
      unfold project at first
      cases projected : scalarOp site.instr with
      | none => simp [projected] at first
      | some decoded =>
        simp [projected] at first
        simp only [wrapperObservations, projected, observations, ← first]
        rw [ih remaining]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem entry_observations (linked : LinkLayout) (s t : CPU)
    (pc : s.pc = t.pc) (stack : s.reg 2 = t.reg 2) :
    wrapperObservations s (entryPrefix linked) = wrapperObservations t (entryPrefix linked) := by
  unfold entryPrefix
  rw [local_observations (entry_ops linked), local_observations (entry_ops linked)]
  have stackVal : s.regs[2] = t.regs[2] := stack
  simp (config := {decide := true}) [observations, prefixOps, savedRegs, Instruction.step, Op.accesses,
    CPU.advance, CPU.put, CPU.reg, CPU.write, pc, stackVal]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem exit_observations (linked : LinkLayout) (s t : CPU)
    (pc : s.pc = t.pc) (stack : s.reg 2 = t.reg 2) :
    wrapperObservations s (exitSuffix linked) = wrapperObservations t (exitSuffix linked) := by
  unfold exitSuffix
  rw [local_observations (exit_ops linked), local_observations (exit_ops linked)]
  have stackVal : s.regs[2] = t.regs[2] := stack
  simp (config := {decide := true}) [observations, exitOps, savedRegs, Instruction.step, Op.accesses,
    CPU.advance, CPU.put, CPU.reg, pc, stackVal]

theorem argument_observations (edge : Edge) (linked : LinkLayout) (s t : CPU) (pc : s.pc = t.pc) :
    wrapperObservations s (edge.arguments linked) = wrapperObservations t (edge.arguments linked) := by
  rw [local_observations (edge.argument_ops linked), local_observations (edge.argument_ops linked)]
  cases edge <;> simp [Edge.argumentOps, setup, observations, Instruction.step, Op.accesses,
    CPU.advance, CPU.put, pc]

theorem status_observations (linked : LinkLayout) (s t : CPU) (pc : s.pc = t.pc)
    (same : s.reg 10#5 = 4#64 ↔ t.reg 10#5 = 4#64) :
    wrapperObservations s (statusSites linked (decide (s.reg 10#5 = 4#64))) =
      wrapperObservations t (statusSites linked (decide (t.reg 10#5 = 4#64))) := by
  rw [local_observations (status_layout linked _).1, local_observations (status_layout linked _).1]
  by_cases bad : s.reg 10#5 = 4#64
  · have also := same.mp bad
    simp (config := {decide := true}) [CPU.reg] at bad also
    simp (config := {decide := true}) [statusOps, observations, Op.accesses, loadFour, skipInvalid,
      invalid, Instruction.step, CPU.put, Branch.taken, CPU.advance, CPU.reg, pc, bad, also]
  · have other : t.reg 10#5 ≠ 4#64 := fun h => bad (same.mpr h)
    simp [statusOps,observations,Op.accesses,loadFour,skipInvalid,Instruction.step,
      CPU.advance,CPU.put,pc,bad,other]

theorem LogicalLocalPath.observations_append {linked : LinkLayout} {base : Addr}
    {s out : CPU} {a : List Site} (ran : LogicalLocalPath linked base s a out) (b : List Site) :
    wrapperObservations s (a ++ b) = wrapperObservations s a ++ wrapperObservations out b := by
  induction ran with
  | nil => rfl
  | cons instruction _ ih =>
    simp only [List.cons_append, wrapperObservations, instruction.projection, ih, List.append_assoc]

theorem tail_observations (linked : LinkLayout) (base : Addr) (s t : CPU)
    (sPC : s.pc = base + 0x68#64) (tPC : t.pc = base + 0x68#64) (stack : s.reg 2 = t.reg 2)
    (same : s.reg 10#5 = 4#64 ↔ t.reg 10#5 = 4#64)
    (sGrants : FetchForBlock s (statusSites linked (decide (s.reg 10#5 = 4#64))))
    (tGrants : FetchForBlock t (statusSites linked (decide (t.reg 10#5 = 4#64)))) :
    wrapperObservations s (TailBlock linked s) = wrapperObservations t (TailBlock linked t) := by
  unfold TailBlock
  rw [(status_path linked base s sPC sGrants).observations_append,
    (status_path linked base t tPC tGrants).observations_append,
    status_observations linked s t (sPC.trans tPC.symm) same]
  have pc := (status_effect s).2.1.trans
    ((congrArg (· + 8) (sPC.trans tPC.symm)).trans (status_effect t).2.1.symm)
  have sp := (status_effect s).2.2.2.trans (stack.trans (status_effect t).2.2.2.symm)
  rw [exit_observations linked _ _ pc sp]

end Discv5.IDSign.RISCV64
