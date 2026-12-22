import ImportedProofs.Secp256k1Sign.StepTailRowsRISCV64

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

open Crypto.Baseline (BorrowScope)
variable {scope : BorrowScope} {K L Q M R : Word → Prop} {j : Input}
  {x v w t' x' v' : CPU} {tr tr' : Report}

structure Loans (scope : BorrowScope) (s : CPU) (i : Input) : Prop where
  survey : SurveyLoan scope s i
  commit : ∀ es, i.check = .ready es → CommitLoan scope s i

structure LocalTrace where
  report : Report
  boundary : BoundaryRows
  setup : ReadRows
  loop : List ReadRows
  finish : ReadRows

def localTrace (s x : CPU) (i : Input) (tr : Report) : LocalTrace :=
  ⟨tr,boundaryRows s x i tr,
    if tr.step.seed.isSome then setupRows s tr.step.clock.length else [],
    tr.loop.map iterationRows,
    if tr.step.seed.isSome then tailRows else []⟩

def LocalTrace.blocks (log : LocalTrace) : List ReadRows :=
  log.boundary.blocks ++ [log.setup,log.finish] ++ log.loop

def LocalTrace.safe (log : LocalTrace) (scope : BorrowScope) :=
  ∀ rows ∈ log.blocks, RowsLoan scope rows

theorem Observed.local_same (one : Observed P L K l base s t x v i tr)
    (two : Observed Q M R l base w t' x' v' j tr')
    (a : Permit P L K l base s i) (d : Permit Q M R l base w j)
    (pub : Comparable P Q l base s w i j) :
    localTrace s x i tr = localTrace w x' j tr' := by
  have eq := one.same two a d pub
  subst tr'
  rw [localTrace,localTrace,one.boundary two a d pub,setupRows,setupRows,clockRows,clockRows,
    pub.call.state,pub.call.tick,pub.call.events,pub.call.scratch,pub.call.output]

theorem SeedLog.ready {ops seed} (h : SeedLog L K l base t i x ops seed)
    (hit : seed.isSome) : ∃ es, i.check = .ready es := by
  cases h with
  | reject => contradiction
  | send ok => exact ⟨_,ok⟩

theorem Observed.local_safe (one : Observed P L K l base s t x v i tr)
    (a : Permit P L K l base s i) (loans : Loans scope s i) :
    (localTrace s x i tr).safe scope := by
  intro rows hit
  simp only [LocalTrace.blocks,localTrace,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with ((boundary | rfl | rfl) | loop)
  · exact one.boundary_safe a loans.survey _ boundary
  · split
    next yes =>
      obtain ⟨_,ok⟩ := one.record.reseed.ready yes
      exact (loans.commit _ ok).setup ok _
    next => simp [RowsLoan]
  · split
    next => exact tail_loan
    next => simp [RowsLoan]
  · obtain ⟨it,mem,rfl⟩ := List.mem_map.mp loop
    exact (one.loop_safe a loans.survey it mem).1

end Discv5.Step.RISCV64
