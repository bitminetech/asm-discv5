import ImportedProofs.Secp256k1Sign.RecordChangeCommit
import ImportedProofs.Secp256k1Sign.RecordChangeNestedX86_64

namespace Discv5.RecordChange.X86_64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {base : Address} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

/-- Data remaining live across the signing call. The two runs can have
    independent snapshots, keys, padding, private stacks and peer schedules. -/
structure Journal (c : NestedBuild l base (Change.next x req.writes))
    (before saved : StateBytes) : Prop where
  seq : Sequence before x.seq
  backup : Snapshot before saved
  staged : Same (stateAt (byteView c.cpu.mem) (statePtr c.cpu)) (prepared before x req.writes)

def Resumed (c : NestedBuild l base (Change.next x req.writes)) (v : Cpu)
    (before saved : StateBytes) (capacity used : Nat) :=
  Resume before saved x req.writes c.key capacity used
    (stateAt (byteView (execute leave v).mem) (statePtr c.cpu)) (execute leave v).regs.rax

theorem build_pair {other copy : StateBytes}
    (a b : NestedBuild l base (Change.next x req.writes))
    (ea : a.Environment) (eb : b.Environment) (ta tb : Nat)
    (room : full x req.writes = false) (space : 328 ≤ capacity - 24 - used)
    (one : Journal (req := req) a before saved) (two : Journal (req := req) b other copy)
    (same : Public a.cpu b.cpu (Change.next x req.writes) a.key b.key) :
    plan x req a.key = plan x req b.key ∧
    ∃ v w tr xs ys, a.Scheduled ea ta v tr xs ∧ b.Scheduled eb tb w tr ys ∧
      Allowed a.scope xs ∧ Allowed b.scope ys ∧
      Resumed (req := req) a v before saved capacity used ∧
      Resumed (req := req) b w other copy capacity used := by
  refine ⟨plan_public req (fun _ => congrArg Prod.fst same.release),?_⟩
  obtain ⟨v,w,ts,fields,more,more',obs,left,right,calls,exit⟩ :=
    a.loans.resources.observed b.loans.resources ea eb ta tb same
  have ga := left.guarantees a.loans.resources
  have gb := right.guarantees b.loans.resources
  refine ⟨v,w,_,_,_,⟨⟨ts,fields,more,obs,left,rfl,rfl⟩,
    ga.2.1.1.pc,NestedBuild.protect (c := a) (v := v) ga.2.2.1⟩,
    ⟨⟨ts,fields,more',obs,right,report_public calls exit ts fields obs,rfl⟩,
      gb.2.1.1.pc,NestedBuild.protect (c := b) (v := w) gb.2.2.1⟩,left.safe a.loans,right.safe b.loans,?_,?_⟩
  · exact resume room space one.seq one.backup one.staged (left.guarantees a.loans.resources).1
  · exact resume room space two.seq two.backup two.staged (right.guarantees b.loans.resources).1

end Discv5.RecordChange.X86_64
