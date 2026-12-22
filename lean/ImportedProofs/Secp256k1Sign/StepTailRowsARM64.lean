import ImportedProofs.Secp256k1Sign.StepLoopLoanARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}


open Crypto.Baseline (BorrowScope)
variable {scope : BorrowScope} {K L : Word → Prop} {u v y z : State} {tr : Report}

def tailRows : ReadRows :=
  [] :: callRows ++ ([] :: callRows) ++ [[]]

theorem Committed.tail_rows (c : Committed L K l base t v y z i es)
    (_h : Survey P l base s t i) :
    ∃ w, TimerStage l base (v.readReg64 .x19) (v.readReg64 (.gpr 23)) i es y w ∧
      WakeStage l base (v.readReg64 .x19) (v.readReg64 (.gpr 23)) i w z ∧
      (cursorData tailMove y ++ cursorData [branch l .timers] (placed y)) ++
        (cursorData tailMove w ++ cursorData [branch l .wakeup] (placed w)) ++
        cursorData successOps z = tailRows := by
  obtain ⟨w,timer,wake⟩ := c.tail.order
  refine ⟨w,timer,wake,?_⟩
  rw [tail_data,tail_data,success_data,call_data,call_data]
  rfl

theorem tail_loan :
    RowsLoan scope (tailRows) := by
  simp [tailRows,callRows,RowsLoan,RowLoan,DataLoan]

end Discv5.Step.ARM64
