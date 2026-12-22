import ImportedProofs.Secp256k1Sign.StepBoundaryRowsRISCV64
import ImportedProofs.Secp256k1Sign.StepLoans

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
variable {scope : BorrowScope} {ds : ReadRows}

def DataLoan (scope : BorrowScope) : Access → Prop
  | .fetch .. => False
  | .read addr width => width = .double ∧ SpanLoan scope false addr 8
  | .write addr width => width = .double ∧ SpanLoan scope true addr 8

def transfer : Access → Transfer
  | .read addr _ => ⟨false,addr⟩
  | .write addr _ => ⟨true,addr⟩
  | .fetch addr _ => ⟨false,addr⟩

def RowLoan (scope : BorrowScope) (data : List Access) :=
  ∀ d ∈ data, DataLoan scope d

def RowsLoan (scope : BorrowScope) (ds : ReadRows) :=
  ∀ row ∈ ds, RowLoan scope row

theorem DataLoan.safe {d} (h : DataLoan scope d) :
    Crypto.Baseline.CallAccess scope (transfer d).event ∧
    ∀ peer, EnvironmentAccess scope peer → ¬DataRace (transfer d).event peer := by
  have ok : SpanLoan scope (transfer d).write (transfer d).address 8 := by
    cases d with
    | fetch => contradiction
    | read | write => exact h.2
  exact ⟨(transfer d).allowed ok,(transfer d).no_race ok⟩

theorem RowsLoan.safe (h : RowsLoan scope ds) :
    ∀ row ∈ ds, ∀ d ∈ row,
      Crypto.Baseline.CallAccess scope (transfer d).event ∧
      ∀ peer, EnvironmentAccess scope peer → ¬DataRace (transfer d).event peer := by
  intro row hit
  have loan := h row hit
  exact fun d hd => (loan d hd).safe

theorem RowsLoan.append {ys : ReadRows} (a : RowsLoan scope ds) (b : RowsLoan scope ys) :
    RowsLoan scope (ds ++ ys) := by
  intro row hit
  exact (List.mem_append.mp hit).elim (a row) (b row)

theorem RowsLoan.take (a : RowsLoan scope ds) (count : Nat) :
    RowsLoan scope (ds.take count) :=
  fun row hit => a row (List.mem_of_mem_take hit)

theorem RowsLoan.empty (k : Nat) : RowsLoan scope (List.replicate k ([])) := by
  intro row hit
  rw [(List.mem_replicate.mp hit).2]
  simp [RowLoan]

theorem RowLoan.valid {d : List Access} {ptr : Word}
    (h : ValidRead ptr n d) (input : SpanLoan scope false ptr n) :
    RowLoan scope d := by
  rcases h with rfl | ⟨k,fit,rfl⟩
  · simp [RowLoan]
  · simp [RowLoan,DataLoan,input.slice k fit]

end Discv5.Step.RISCV64
