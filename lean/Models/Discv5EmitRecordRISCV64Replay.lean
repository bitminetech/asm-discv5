import Proofs.Discv5EmitRecordRISCV64Fetch

namespace Discv5.EmitRecord.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Access)

structure Transcript where
  before : List Access
  action : Discv5.Action.RISCV64.Transcript
  payload : List Access
  copy : List Discv5.Copy.RISCV64.Access
  after : List Access

def Transcript.body (trace : Transcript) : List Access := trace.before ++ trace.payload ++ trace.after

def Transcript.length (trace : Transcript) : Nat := trace.body.length + trace.action.length + trace.copy.length

inductive Completed (base : Address) (s : Machine) : Machine → Transcript → Prop where
  | dropped {a b c t : Machine} {before branch after : List Access} {action : Discv5.Action.RISCV64.Transcript} :
      BodyReplay base (link s) s before a → a.regs.get? .PC = some (actionPC base) →
      link a = actionResume base → Discv5.Action.RISCV64.Completed (actionPC base) a b action →
      b.regs.get? .x10 = some 0#64 → BodyReplay base (link s) b branch c → branch.length = 1 →
      c.regs.get? .PC = some (copyResume base) → BodyReplay base (link s) c after t →
      t.regs.get? .PC = some (link s) → Completed base s t ⟨before, action, branch, [], after⟩
  | emitted {a b c d t : Machine} {before middle after : List Access} {action : Discv5.Action.RISCV64.Transcript}
      {copy : List Discv5.Copy.RISCV64.Access} :
      BodyReplay base (link s) s before a → a.regs.get? .PC = some (actionPC base) →
      link a = actionResume base → Discv5.Action.RISCV64.Completed (actionPC base) a b action →
      b.regs.get? .x10 ≠ some 0#64 → BodyReplay base (link s) b middle c →
      c.regs.get? .PC = some (copyPC base) → Discv5.Copy.RISCV64.link c = copyResume base →
      Discv5.Copy.RISCV64.Call (copyPC base) c d copy → BodyReplay base (link s) d after t →
      t.regs.get? .PC = some (link s) → Completed base s t ⟨before, action, middle, copy, after⟩

end Discv5.EmitRecord.RISCV64
