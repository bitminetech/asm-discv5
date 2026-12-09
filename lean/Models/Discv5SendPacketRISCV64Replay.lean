import Proofs.Discv5SendPacketRISCV64Fetch

namespace Discv5.SendPacket.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Access)

structure Transcript where
  before : List Access
  action : Discv5.Action.RISCV64.Transcript
  identifier : List Access
  copyId : List Discv5.Copy.RISCV64.Access
  record : List Access
  copyRecord : List Discv5.Copy.RISCV64.Access
  after : List Access

def Transcript.body (trace : Transcript) : List Access :=
  trace.before ++ trace.identifier ++ trace.record ++ trace.after

def Transcript.copy (trace : Transcript) : List Discv5.Copy.RISCV64.Access :=
  trace.copyId ++ trace.copyRecord

def Transcript.length (trace : Transcript) : Nat := trace.body.length + trace.action.length + trace.copy.length

inductive Completed (base : Address) (s : Machine) : Machine → Transcript → Prop where
  | dropped {a b c t : Machine} {before branch after : List Access} {action : Discv5.Action.RISCV64.Transcript} :
      BodyReplay base (link s) s before a → a.regs.get? .PC = some (actionPC base) →
      link a = actionResume base → Discv5.Action.RISCV64.Completed (actionPC base) a b action →
      b.regs.get? .x10 = some 0#64 → BodyReplay base (link s) b branch c → branch.length = 1 →
      c.regs.get? .PC = some (copyResume base) → BodyReplay base (link s) c after t →
      t.regs.get? .PC = some (link s) → Completed base s t ⟨before, action, branch, [], [], [], after⟩
  | emitted {a b c d e f t : Machine} {before identifier record after : List Access}
      {action : Discv5.Action.RISCV64.Transcript} {copyId copyRecord : List Discv5.Copy.RISCV64.Access} :
      BodyReplay base (link s) s before a → a.regs.get? .PC = some (actionPC base) →
      link a = actionResume base → Discv5.Action.RISCV64.Completed (actionPC base) a b action →
      b.regs.get? .x10 ≠ some 0#64 → BodyReplay base (link s) b identifier c →
      c.regs.get? .PC = some (copyPC base) → Discv5.Copy.RISCV64.link c = endpointResume base →
      Discv5.Copy.RISCV64.Call (copyPC base) c d copyId → BodyReplay base (link s) d record e →
      e.regs.get? .PC = some (copyPC base) → Discv5.Copy.RISCV64.link e = copyResume base →
      Discv5.Copy.RISCV64.Call (copyPC base) e f copyRecord → BodyReplay base (link s) f after t →
      t.regs.get? .PC = some (link s) →
      Completed base s t ⟨before, action, identifier, copyId, record, copyRecord, after⟩

end Discv5.SendPacket.RISCV64
