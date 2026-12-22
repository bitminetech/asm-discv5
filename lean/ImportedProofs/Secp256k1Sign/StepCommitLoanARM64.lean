import ImportedProofs.Secp256k1Sign.StepSetupRowsARM64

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
variable {scope : BorrowScope} {K L : Word → Prop} {x v z : State} {tr : Report}

def callRows : ReadRows := [[]]

def setupRows (s : State) : ReadRows :=
  clockRows s ++ callRows ++ queueRows (s.readReg64 .x4) (s.readReg64 .x2)

theorem Seeded.setup_data (seed : Seeded L l base t (clockEnd t) z i es)
    (h : Survey P l base s t i) (a : Permit P L K l base s i)
    (ok : i.check = .ready es) :
    cursorData (clockTest ++ clockStores) t ++ cursorData [branch l .reseed] (clockEnd t) ++ cursorData queueCode z =
      setupRows s := by
  rw [h.clock_data a ok,seed.queue_data_eq h a ok,call_data]
  rfl

structure CommitLoan (scope : BorrowScope) (s : State) (i : Input) : Prop where
  survey : SurveyLoan scope s i
  clock : SpanLoan scope false (s.readReg64 .x1) 8
  prior : SpanLoan scope true ((s.readReg64 .x0) + 152) 8
  work : SpanLoan scope true (s.readReg64 .x3) 32
  output : SpanLoan scope true (s.readReg64 .x4) 24

theorem push_loan :
    RowsLoan scope (callRows) := by
  simp [callRows,RowsLoan,RowLoan,DataLoan]

theorem CommitLoan.setup (h : CommitLoan scope s i) (ok : i.check = .ready es) :
    RowsLoan scope (setupRows s) := by
  unfold setupRows clockRows
  refine ((RowsLoan.append ?_ ?_).append push_loan).append ?_
  · unfold timeRows
    simp [RowsLoan,RowLoan,DataLoan]
    exact ⟨h.clock,h.prior.read⟩
  · simp [storeRows,RowsLoan,RowLoan,DataLoan]
    exact ⟨h.prior,h.work.slice 24 (by decide),h.work.slice 8 (by decide),h.work.slice 16 (by decide)⟩
  · simp [queueRows,RowsLoan,RowLoan,DataLoan]
    exact ⟨h.output.slice 8 (by decide),h.output.slice 16 (by decide),
      (h.survey.header ((ready_iff _ _).mp ok).1).slice 8 (by decide)⟩

end Discv5.Step.ARM64
