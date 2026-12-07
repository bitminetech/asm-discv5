import Proofs.Discv5LocalRecordRISCV64Arguments

namespace Discv5.LocalRecord.RISCV64

open LeanRV64D Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Access)

structure Transcript where
  before : List Access
  copy : List Discv5.Copy.RISCV64.Access
  after : List Access

def Transcript.body (trace : Transcript) : List Access := trace.before ++ trace.after

def Transcript.length (trace : Transcript) : Nat := trace.body.length + trace.copy.length

inductive Completed (base : Address) (s : Machine) : Machine → Transcript → Prop where
  | short {t : Machine} {body : List Access} :
      BodyReplay base (link s) s body t → t.regs.get? .PC = some (link s) →
        Completed base s t ⟨body, [], []⟩
  | copied {u v t : Machine} {before after : List Access} {copy : List Discv5.Copy.RISCV64.Access} :
      BodyReplay base (link s) s before u → u.regs.get? .PC = some (copyPC base) →
      Discv5.Copy.RISCV64.link u = copyResume base →
      Discv5.Copy.RISCV64.Call (copyPC base) u v copy →
      BodyReplay base (link s) v after t → t.regs.get? .PC = some (link s) →
        Completed base s t ⟨before, copy, after⟩

end Discv5.LocalRecord.RISCV64
