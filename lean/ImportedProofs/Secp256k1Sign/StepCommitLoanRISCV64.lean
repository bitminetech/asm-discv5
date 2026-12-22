import ImportedProofs.Secp256k1Sign.StepSetupRowsRISCV64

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
variable {scope : BorrowScope} {K L : Word → Prop} {x v z : CPU} {tr : Report}

def callRows : ReadRows := [[]]

def setupRows (s : CPU) (len : Nat) : ReadRows :=
  clockRows s len ++ callRows ++ queueRows (s.reg 14) (s.reg 12)

theorem Seeded.setup_data (seed : Seeded L l base t (clockEnd t) z i es)
    (h : Survey P l base s t i) (a : Permit P L K l base s i)
    (ok : i.check = .ready es) :
    cursorData (clockOps t) t ++ [[]] ++ cursorData (queueCode.map ordinary) z =
      setupRows s (clockOps t).length := by
  rw [h.clock_data a ok,seed.queue_data_eq h a ok]
  rfl

structure CommitLoan (scope : BorrowScope) (s : CPU) (i : Input) : Prop where
  survey : SurveyLoan scope s i
  clock : SpanLoan scope false (s.reg 11) 8
  prior : SpanLoan scope true ((s.reg 10) + 152) 8
  work : SpanLoan scope true (s.reg 13) 32
  output : SpanLoan scope true (s.reg 14) 24

theorem push_loan :
    RowsLoan scope (callRows) := by
  simp [callRows,RowsLoan,RowLoan,DataLoan]

theorem CommitLoan.setup (h : CommitLoan scope s i) (ok : i.check = .ready es) (len : Nat) :
    RowsLoan scope (setupRows s len) := by
  unfold setupRows clockRows
  refine ((RowsLoan.append ?_ ?_).append push_loan).append ?_
  · unfold timeRows
    apply RowsLoan.take
    simp [RowsLoan,RowLoan,DataLoan]
    exact ⟨h.clock,h.prior.read⟩
  · simp [storeRows,RowsLoan,RowLoan,DataLoan]
    exact ⟨h.prior,h.work.slice 24 (by decide),h.work.slice 8 (by decide),h.work.slice 16 (by decide)⟩
  · simp [queueRows,RowsLoan,RowLoan,DataLoan]
    exact ⟨h.output.slice 8 (by decide),h.output.slice 16 (by decide),
      (h.survey.header ((ready_iff _ _).mp ok).1).slice 8 (by decide)⟩

end Discv5.Step.RISCV64
