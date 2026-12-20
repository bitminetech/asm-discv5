import ImportedProofs.Secp256k1Sign.RecordChangeCommit
import ImportedProofs.Secp256k1Sign.RecordChangeNestedRISCV64

namespace Discv5.RecordChange.RISCV64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address)
open LeanRV64D Crypto.RISCV64
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (TranslatedMemory)

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {layout : TranslatedMemory} {p : Placement} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

/-- Data remaining live across the signing call. The two runs can have
    independent snapshots, keys, padding, private stacks and peer schedules. -/
structure Journal (c : NestedBuild l layout p (Change.next x req.writes))
    (before saved : StateBytes) : Prop where
  seq : Sequence before x.seq
  backup : Snapshot before saved
  staged : Same (stateAt c.cpu.mem (statePtr c.cpu)) (prepared before x req.writes)

def Resumed (c : NestedBuild l layout p (Change.next x req.writes)) (v : CPU)
    (before saved : StateBytes) (capacity used : Nat) :=
  Resume before saved x req.writes c.key capacity used
    (stateAt (exitState v).mem (statePtr c.cpu)) ((exitState v).reg 10)

theorem build_pair {other copy : StateBytes}
    (a b : NestedBuild l layout p (Change.next x req.writes))
    (ea : a.Environment) (eb : b.Environment) (ta tb : Nat)
    (room : full x req.writes = false) (space : 328 ≤ capacity - 24 - used)
    (one : Journal (req := req) a before saved) (two : Journal (req := req) b other copy)
    (same : Public a.cpu b.cpu (Change.next x req.writes) a.key b.key) :
    plan x req a.key = plan x req b.key ∧
    ∃ v w out last trace, a.Scheduled ea ta v out trace ∧ b.Scheduled eb tb w last trace ∧
      Covered layout trace ∧
      Resumed (req := req) a v before saved capacity used ∧
      Resumed (req := req) b w other copy capacity used := by
  refine ⟨plan_public req (fun _ => congrArg Prod.fst same.release),?_⟩
  obtain ⟨v,w,out,last,ts,fields,more,more',obs,left,right,calls,exit⟩ :=
    (a.entry ea).observed (b.entry eb) ea.peers eb.peers ta tb same
  have equal := accesses_public calls exit ts fields obs
  obtain ⟨va,aa,_⟩ := left.execution.platform
  obtain ⟨vb,ab,_⟩ := right.execution.platform
  have frameA := (left.guarantees (a.entry ea)).2.2.1
  have frameB := (right.guarantees (b.entry eb)).2.2.1
  refine ⟨v,w,out,last,_,⟨⟨ts,fields,more,obs,left,rfl⟩,
    va.regs.pc.trans (congrArg some aa.continuation),NestedBuild.protect (c := a) (v := v) frameA⟩,
    ?_,left.nested_safe (a.entry ea) a.loans,?_,?_⟩
  · rw [equal]
    exact ⟨⟨ts,fields,more',obs,right,rfl⟩,
      vb.regs.pc.trans (congrArg some ab.continuation),NestedBuild.protect (c := b) (v := w) frameB⟩
  · exact resume room space one.seq one.backup one.staged (left.guarantees (a.entry ea)).1
  · exact resume room space two.seq two.backup two.staged (right.guarantees (b.entry eb)).1

end Discv5.RecordChange.RISCV64
