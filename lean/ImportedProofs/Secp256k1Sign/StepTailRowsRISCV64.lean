import ImportedProofs.Secp256k1Sign.StepLoopLoanRISCV64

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
variable {scope : BorrowScope} {K L : Word → Prop} {u v y z : CPU} {tr : Report}

def tailRows : ReadRows :=
  [] :: callRows ++ ([] :: callRows) ++ [[]]

theorem Committed.tail_rows (c : Committed L K l base t v y z i es)
    (_h : Survey P l base s t i) :
    ∃ w, TimerStage l base (v.reg 9) (v.reg 21) i es y w ∧
      WakeStage l base (v.reg 9) (v.reg 21) i w z ∧
      (cursorData (tailMove.map ordinary) y ++ [[]]) ++
        (cursorData (tailMove.map ordinary) w ++ [[]]) ++
        cursorData (successOps.map ordinary) z = tailRows := by
  obtain ⟨w,timer,wake⟩ := c.tail.order
  refine ⟨w,timer,wake,?_⟩
  rw [tail_data,tail_data,success_data]
  rfl

theorem tail_loan :
    RowsLoan scope (tailRows) := by
  simp [tailRows,callRows,RowsLoan,RowLoan,DataLoan]

end Discv5.Step.RISCV64
