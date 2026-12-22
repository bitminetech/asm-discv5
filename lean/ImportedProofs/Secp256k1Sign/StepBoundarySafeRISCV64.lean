import ImportedProofs.Secp256k1Sign.StepFrameLoanRISCV64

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


open Crypto.Baseline (BorrowScope EnvironmentAccess DataRace)
variable {scope : BorrowScope} {K L : Word → Prop} {x v : CPU} {tr : Report}

theorem Observed.advance_data (one : Observed P L K l base s t x v i tr)
    (a : Permit P L K l base s i) (room : 65536 ≤ i.scratch) :
    ∃ u, Advances l base i.events (scanning s) 0 i.count u tr.step.checks
        (boundaryRows s x i tr).advances ∧
      Run l base u tr.budget t ∧
      cursorData tr.budget u = (boundaryRows s x i tr).budget := by
  have data := one.budget.data a one.record.run.survey
  have info := one.budget
  unfold BudgetLog at info
  rw [if_neg (Nat.not_lt.mpr room)] at data info
  obtain ⟨u,walk,run,eq⟩ := data
  have advances := walk.advances info.1
  exact ⟨u,advances,run,eq⟩

theorem SurveyLoan.checks (h : SurveyLoan scope s i)
    (one : Observed P L K l base s t x v i tr) :
    ∀ rows ∈ tr.rows, RowsLoan scope rows := by
  intro rows hit d hd
  by_cases room : 65536 ≤ i.scratch
  · have ok := one.reads.inside rows hit d hd
    exact RowLoan.valid ok (h.stream room)
  · have info := one.reads
    unfold ReadScan at info
    rw [if_pos (Nat.lt_of_not_le room)] at info
    rw [info.2.2] at hit
    cases hit

def BoundaryRows.blocks (b : BoundaryRows) :=
  [b.opening,b.budget,b.leave] ++ b.checks ++ b.keys ++ b.advances

def BoundaryRows.safe (b : BoundaryRows) (scope : BorrowScope) :=
  ∀ rows ∈ b.blocks, RowsLoan scope rows

theorem Observed.boundary_safe (one : Observed P L K l base s t x v i tr)
    (a : Permit P L K l base s i) (h : SurveyLoan scope s i) :
    (boundaryRows s x i tr).safe scope := by
  intro rows hit
  simp only [BoundaryRows.blocks,boundaryRows,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with ((((rfl | rfl | rfl) | check) | keys) | next)
  · exact h.opening a
  · exact h.budget one
  · rw [one.record.run.restore a]; exact h.restore
  · exact h.checks one _ check
  · obtain ⟨log,_,rfl⟩ := List.mem_map.mp keys
    exact h.key log
  · exact h.advance one _ next

theorem BoundaryRows.safe.concurrent {b : BoundaryRows} (h : b.safe scope) :
    ∀ rows ∈ b.blocks, ∀ row ∈ rows, ∀ d ∈ row,
      ∀ peer, EnvironmentAccess scope peer → ¬DataRace (transfer d).event peer :=
  fun rows hit row mem _ hd => ((h rows hit).safe row mem _ hd).2

end Discv5.Step.RISCV64
