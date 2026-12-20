import ImportedProofs.Secp256k1Sign.RecordChangeSegmentsRISCV64

namespace Discv5.RecordChange.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (wrapperObservations scalarTrace)

set_option maxHeartbeats 8000000
set_option maxRecDepth 50000

def Segment.operands (s : CPU) : Segment → List Access
  | .enter => (savedRegs.map fun (_,i) => Access.write
      (frameSP s + BitVec.ofNat 64 (i * 8)) .double) ++ [Access.read (s.reg 10 + 8) .double]
  | .select => [Access.read (s.reg 9 + 8) .double]
  | .entry => [Access.read (s.reg 9 + 16) .double,Access.read (s.reg 9 + 40) .double]
  | .increment | .decrement =>
      [Access.read (s.reg 18 + 104) .double,Access.write (s.reg 18 + 104) .double]
  | .exit => savedRegs.map fun (_,i) => Access.read (s.reg 2 + BitVec.ofNat 64 (i * 8)) .double
  | _ => []

theorem Segment.data (b : Segment) (s : CPU) :
    Reseed.RISCV64.dataTrace b.ops s = b.operands s := by
  cases b <;>
    simp (config := {decide := true}) [ops,description,operands,Reseed.RISCV64.dataTrace,
      prepare,saves,savedRegs,arguments,selectEvent,endpointArgs,entryArgs,checkStatus,sequenceOps,
      restoreArgs,exitOps,Instruction.step,Op.accesses,CPU.advance,CPU.put,CPU.reg,CPU.write,
      frameSP,BitVec.sub_eq_add_neg,BitVec.add_assoc]

def Segment.SameInputs (s t : CPU) : Segment → Prop
  | .enter => s.reg 2 = t.reg 2 ∧ s.reg 10 = t.reg 10
  | .select | .entry => s.reg 9 = t.reg 9
  | .increment | .decrement => s.reg 18 = t.reg 18
  | .exit => s.reg 2 = t.reg 2
  | _ => True

theorem Segment.public (b : Segment) {s t : CPU} (pc : s.pc = t.pc) (same : b.SameInputs s t) :
    wrapperObservations s b.code = wrapperObservations t b.code := by
  rw [b.observations,b.observations]
  cases b <;> simp (config := {decide := true}) [SameInputs,CPU.reg] at same
  all_goals
    simp_all (config := {decide := true}) [scalarTrace,ops,description,prepare,saves,savedRegs,
      arguments,selectEvent,endpointArgs,entryArgs,checkStatus,sequenceOps,restoreArgs,exitOps,
      Instruction.step,Op.accesses,CPU.advance,CPU.put,CPU.reg,CPU.write]

theorem Segment.execution (b : Segment) {base : Addr} {s : CPU} (loaded : CallerCode base s)
    (start : s.pc = base + BitVec.ofNat 64 b.offset)
    (allowed : ∀ a ∈ b.operands s, a.permitted s.mem = true) :
    LogicalLocalPath base s b.code (applyArgs b.ops s) :=
  b.path loaded start (by rw [b.data];exact allowed)

end Discv5.RecordChange.RISCV64
