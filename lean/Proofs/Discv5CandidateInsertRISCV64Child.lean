import Proofs.Discv5CandidateInsertRISCV64Execute
import Proofs.Discv5CandidateFindRISCV64Run
import Proofs.Discv5CandidateFindRISCV64Deterministic

namespace Discv5.CandidateInsert.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)

local notation "CompareReq" => Discv5.Requirements.ByteEqual.RISCV64.requirements
local notation "FindReq" => Discv5.CandidateFind.RISCV64.requirements
local notation "CloserReq" => Discv5.Requirements.Closer.RISCV64.requirements
local notation "CopyReq" => Discv5.Copy.RISCV64.requirements

/-- The calling proof takes the four checked contracts as evidence. The
expected statement and the native replay relation do not import these proofs. -/
structure Checked : Prop where
  compare : Equal CompareReq
  find : Equal FindReq
  closer : Equal CloserReq
  copy : Equal CopyReq

theorem child_terminates {base : Address} {s : Machine} (checked : Checked)
    (callee : Callee) (p : Placement)
    (entry : match callee with
      | .equal => Discv5.Requirements.ByteEqual.RISCV64.Entry (view p s) s
      | .find => Discv5.CandidateFind.RISCV64.Entry p s (childPC base .find)
      | .closer => Discv5.Requirements.Closer.RISCV64.Entry (view p s) s
      | .copy => Discv5.Copy.RISCV64.Entry
          ⟨p.physical, p.executable, p.writable, p.readable, p.ordinary⟩ (childPC base .copy) s) :
    ∃ t trace, ChildRun base callee s trace t ∧ t.regs.get? .PC = some (link s) := by
  cases callee with
  | equal =>
    obtain ⟨t, trace, call, _⟩ := (checked.compare.termination (view p s) s entry).1
    exact ⟨t, trace.map equalAccess, .equal call, call.2⟩
  | find =>
    obtain ⟨t, trace, call, _⟩ := (checked.find.termination p s (childPC base .find) entry).1
    exact ⟨t, trace.map findAccess, .find call, call.2⟩
  | closer =>
    obtain ⟨t, trace, call, _⟩ := (checked.closer.termination (view p s) s entry).1
    exact ⟨t, trace.map closerAccess, .closer call, call.2⟩
  | copy =>
    obtain ⟨t, trace, call, _⟩ :=
      (checked.copy.termination ⟨p.physical, p.executable, p.writable, p.readable, p.ordinary⟩
        (childPC base .copy) s entry).1
    exact ⟨t, trace.map copyAccess, .copy call, call.returns⟩

theorem compare_returns {base : Address} {p : Placement} {s t : Machine} {trace : List Access}
    (checked : Checked) (entry : Discv5.Requirements.ByteEqual.RISCV64.Entry (view p s) s)
    (call : ChildRun base .equal s trace t) :
    t.regs.get? .x10 = some (Discv5.Requirements.ByteEqual.RISCV64.referenceResult (view p s) s) ∧
      Discv5.Model.ByteEqual.RISCV64.Preserves s t := by
  cases call with
  | equal call =>
    exact ⟨checked.compare.reference (view p s) s t _ entry call,
      (checked.compare.abi (view p s) s t _ entry call).2⟩

theorem find_returns {base : Address} {p : Placement} {s t : Machine} {trace : List Access}
    (checked : Checked) (entry : Discv5.CandidateFind.RISCV64.Entry p s (childPC base .find))
    (call : ChildRun base .find s trace t) :
    Discv5.CandidateFind.RISCV64.Returned p s t ∧ Discv5.CandidateFind.RISCV64.ABIFrame s t ∧
      Discv5.CandidateFind.RISCV64.OutsideSpill p s t ∧ RAMFrame p.ordinary s t := by
  cases call with
  | find call =>
    obtain ⟨u, run, frame, returned, _⟩ := Discv5.CandidateFind.RISCV64.run_call checked.compare entry
    have eq := ((Discv5.CandidateFind.RISCV64.Replay.match_prefix entry run returned call.1).2 call.2).2
    cases eq
    exact ⟨checked.find.reference p s _ _ _ entry call, checked.find.abi p s _ _ _ entry call,
      (checked.find.memorySafety p s _ _ _ entry call).2, frame.stable.2⟩

theorem closer_returns {base : Address} {p : Placement} {s t : Machine} {trace : List Access}
    (checked : Checked) (entry : Discv5.Requirements.Closer.RISCV64.Entry (view p s) s)
    (call : ChildRun base .closer s trace t) :
    t.regs.get? .x10 = some (Discv5.Requirements.Closer.RISCV64.referenceResult (view p s) s) ∧
      Discv5.Model.Closer.RISCV64.Preserves s t := by
  cases call with
  | closer call =>
    exact ⟨checked.closer.reference (view p s) s t _ entry call,
      (checked.closer.abi (view p s) s t _ entry call).2⟩

def copyPlacement (p : Placement) : Discv5.Copy.RISCV64.Placement :=
  ⟨p.physical, p.executable, p.writable, p.readable, p.ordinary⟩

theorem copy_returns {base : Address} {p : Placement} {s t : Machine} {trace : List Access}
    (checked : Checked) (entry : Discv5.Copy.RISCV64.Entry (copyPlacement p) (childPC base .copy) s)
    (call : ChildRun base .copy s trace t) :
    let layout := copyPlacement p
    let output := Discv5.Copy.RISCV64.output s
    Discv5.Copy.RISCV64.inputBytes layout t output.size (Discv5.Copy.RISCV64.pointer s) =
      Discv5.Copy.RISCV64.disclosed layout s ∧
    Discv5.Copy.RISCV64.Kept s t ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
    (∀ physical, ¬Discv5.Copy.RISCV64.outputBacking layout s physical →
      t.mem[physical]? = s.mem[physical]?) ∧ RAMFrame p.ordinary s t := by
  cases call with
  | copy call =>
    have result := checked.copy.reference (copyPlacement p) (childPC base .copy) s t _ entry call
    have abi := checked.copy.abi (copyPlacement p) (childPC base .copy) s t _ entry call
    have safety := checked.copy.memorySafety (copyPlacement p) (childPC base .copy) s t _ entry call
    exact ⟨result.1, abi.1, abi.2.1, safety.2.2.2.1, safety.2.2.2.2⟩

end Discv5.CandidateInsert.RISCV64
