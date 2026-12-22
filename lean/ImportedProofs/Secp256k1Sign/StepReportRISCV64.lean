import ImportedProofs.Secp256k1Sign.StepBudgetLogRISCV64
import ImportedProofs.Secp256k1Sign.StepCheckedScanRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

variable {K L Q M R : Word → Prop} {x y v w t' x' v' : CPU} {j : Input}

structure Report where
  step : StepTrace
  names : List (Option NameTrace)
  budget : List Operation
  rows : List ReadRows
  loop : List Iteration

structure Observed (P L K : Word → Prop) (l : LinkLayout) (base : Word)
    (s t x v : CPU) (i : Input) (tr : Report) : Prop where
  record : Recorded P L K l base s t x v i tr.step
  names : NameScan l base s t i tr.step.checks tr.names
  budget : BudgetLog l base s t i tr.step.checks tr.budget
  reads : ReadScan l base s t i tr.step.checks tr.rows
  events : EventLog L K l base i t x tr.loop
  schedule : tr.loop = iterations base t i
  scan : CheckedScan l base s t i tr.step.checks

theorem Completed.observe (h : Completed P L K l base s t x v i)
    (a : Permit P L K l base s i) (perm : ScanPermission l base s i) :
    ∃ tr, Observed P L K l base s t x v i tr := by
  obtain ⟨tr,log⟩ := h.record a
  obtain ⟨names,items⟩ := log.validation.names
  obtain ⟨rows,data⟩ := log.validation.reads
  obtain ⟨ops,cost⟩ := log.validation.budget a h.survey
  exact ⟨⟨tr,names,ops,rows,iterations base t i⟩,log,items,cost,data,h.body.events,rfl,
    log.validation.authorized a h.survey perm⟩

theorem Observed.bound {tr} (h : Observed P L K l base s t x v i tr) :
    tr.step.checks.length ≤ i.count/16+1 ∧ tr.names.length = tr.step.checks.length ∧
    tr.loop.length ≤ i.count/16+1 ∧ tr.step.calls.length ≤ i.count/16+3 := by
  obtain ⟨scan,calls⟩ := h.record.bound
  exact ⟨scan,h.names.length,by rw [h.schedule];exact iteration_bound _ _ _,calls⟩

theorem Observed.same {tr tr'}
    (one : Observed P L K l base s t x v i tr)
    (two : Observed Q M R l base w t' x' v' j tr')
    (a : Permit P L K l base s i) (d : Permit Q M R l base w j)
    (pub : Comparable P Q l base s w i j) : tr = tr' := by
  have core := one.record.same two.record a d pub
  have h := one.record.run.survey
  have k := two.record.run.survey
  have keys := one.names.same two.names h k pub.call
  have budget := one.budget.same two.budget pub.call
  have rows := one.reads.same two.reads h k pub.call
  have loop := one.schedule.trans ((pub.call.iterations_eq a d h k).trans two.schedule.symm)
  cases tr; cases tr'; congr

end Discv5.Step.RISCV64
