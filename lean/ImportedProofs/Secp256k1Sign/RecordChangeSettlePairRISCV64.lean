import ImportedProofs.Secp256k1Sign.RecordChangeEmittingRISCV64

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

open Discv5.Reseed.RISCV64 (VirtualState NativeEffects)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Crypto.RISCV64.SailPort
variable {parent : Address} {s : CPU}

variable {t w : CPU} {sk : Vector UInt8 32} {live keep : Address → Prop}
    {event : EntrySet.Entry} {b : Bucket.RISCV64.Placement} {m n k out : RegisterMachine}

variable {u z v : CPU} {more also : Address → Prop}
    {a child : NestedBuild l layout p (Change.next x req.writes)}

open Crypto.Baseline (BorrowScope)
variable {r : Runtime layout p.ordinary} {scope : BorrowScope}

open Discv5.Copy.RISCV64 (virtualMemory LinuxBoundary codeRegion)
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
variable {buffer : Address} {actual : Nat} {key alt : Fn} {stack : Address → Prop}

theorem AtBuild.settle_pair {ea : a.Environment} {eb : child.Environment} {ta tb y y' last last' tr}
    {d : Runtime layout p.ordinary} {m' n' : RegisterMachine} {snapshot}
    (one : AtBuild r.initial t w x req a live keep)
    (two : AtBuild d.initial z v x req child more also)
    (run : SignedRun r.initial w x req a capacity used ea ta y last tr)
    (run' : SignedRun d.initial v x req child capacity used eb tb y' last' tr)
    (left : ReturnResources r b m n t x req a.key key live keep buffer actual capacity used snapshot)
    (right : ReturnResources d b m' n' z x req child.key alt more also buffer actual capacity used snapshot)
    (first : Running r a.entered a.cpu) (second : Running d child.entered child.cpu)
    (held : ∀ q, r.reads q → a.scope.protected q ∧ ¬footprint (statePtr a.cpu) (workPtr a.cpu) q)
    (held' : ∀ q, d.reads q → child.scope.protected q ∧ ¬footprint (statePtr child.cpu) (workPtr child.cpu) q)
    (eq : SameCall r.initial d.initial) (release : Release x req a.key child.key) :
    let total := budget l (Change.next x req.writes)
    ∃ f f' endCPU endCPU' states states' tail,
      (Settled r b t w y last (ta + total) x req a.key key buffer actual capacity used f endCPU states tail ∧
        Retained (fun q => left.provision.backup q ∧ left.provision.stackFrame q)
          t.mem.read8 (returnedState endCPU).mem.read8) ∧
      (Settled d b z v y' last' (tb + total) x req child.key alt buffer actual capacity used f' endCPU' states' tail ∧
        Retained (fun q => right.provision.backup q ∧ right.provision.stackFrame q)
          z.mem.read8 (returnedState endCPU').mem.read8) := by
  have lcpu := one.resume_native first left.provision.initial left.provision.text held run
  have rcpu := two.resume_native second right.provision.initial right.provision.text held' run'
  have head := one.continue_native run lcpu left.provision.counter
  have next := two.continue_native run' rcpu right.provision.counter
  have same := release.route_eq
  rcases head with ⟨yes,k,path,cpu⟩|⟨no,k,path,cpu⟩
  · rcases next with ⟨ok,k',steps,cpu'⟩|⟨bad,_⟩
    · obtain ⟨pub,call⟩ := one.emitting run left cpu yes
      obtain ⟨pub',call'⟩ := two.emitting run' right cpu' ok
      obtain ⟨u,v,events,done,done'⟩ := call.issued.pair_at call'.issued (by rw [eq.pc]) eq release
      obtain ⟨f,endCPU,states,firstDone⟩ := one.emitted run left cpu yes path call done
      obtain ⟨g,lastCPU,rightStates,secondDone⟩ := two.emitted run' right cpu' ok steps call' done'
      exact ⟨f,g,endCPU,lastCPU,states,rightStates,.inr events,firstDone,secondDone⟩
    · rw [yes,bad] at same
      contradiction
  · rcases next with ⟨ok,_⟩|⟨bad,k',steps,cpu'⟩
    · rw [no,ok] at same
      contradiction
    · obtain ⟨fail,grant⟩ := one.restore_grant run left cpu no
      obtain ⟨fail',grant'⟩ := two.restore_grant run' right cpu' bad
      obtain ⟨u,v,events,done,done',_⟩ := Recovery.failed_pair used eq fail fail' grant grant'
        one.prepared.ordered left.val right.val
      obtain ⟨f,endCPU,states,firstDone⟩ := one.reverted run left cpu no path done
      obtain ⟨g,lastCPU,rightStates,secondDone⟩ := two.reverted run' right cpu' bad steps done'
      exact ⟨f,g,endCPU,lastCPU,states,rightStates,.inl events,firstDone,secondDone⟩

end Discv5.RecordChange.RISCV64
