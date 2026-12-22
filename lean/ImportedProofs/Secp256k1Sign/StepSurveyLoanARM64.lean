import ImportedProofs.Secp256k1Sign.StepRowLoanARM64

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
variable {scope : BorrowScope} {K L : Word → Prop} {x v : State}

structure SurveyLoan (scope : BorrowScope) (s : State) (i : Input) : Prop where
  stack : SpanLoan scope true (s.sp - 96) 96
  scratch : SpanLoan scope false (s.readReg64 .x3) 8
  header : 65536 ≤ i.scratch → SpanLoan scope false (s.readReg64 .x2) 24
  stream : 65536 ≤ i.scratch → SpanLoan scope false (start (testedScratch s)) i.count
  actions : 65536 ≤ i.scratch → SpanLoan scope false (s.readReg64 .x4) 8

theorem SurveyLoan.save (h : SurveyLoan scope s i) : RowsLoan scope (saveRows (s.sp)) := by
  have stack := h.stack
  simp [saveRows,RowsLoan,RowLoan,DataLoan,and_assoc]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact stack.at_address (k := 0) (by decide) (by bv_omega)
  · exact stack.at_address (k := 8) (by decide) (by bv_omega)
  · exact stack.at_address (k := 16) (by decide) (by bv_omega)
  · exact stack.at_address (k := 24) (by decide) (by bv_omega)
  · exact stack.at_address (k := 32) (by decide) (by bv_omega)
  · exact stack.at_address (k := 40) (by decide) (by bv_omega)
  · exact stack.at_address (k := 48) (by decide) (by bv_omega)
  · exact stack.at_address (k := 56) (by decide) (by bv_omega)
  · exact stack.at_address (k := 64) (by decide) (by bv_omega)
  · exact stack.at_address (k := 72) (by decide) (by bv_omega)
  · exact stack.at_address (k := 80) (by decide) (by bv_omega)
  · exact stack.at_address (k := 88) (by decide) (by bv_omega)

theorem SurveyLoan.restore (h : SurveyLoan scope s i) :
    RowsLoan scope (restoreRows (s.sp - 96)) := by
  have stack := h.stack
  simp [restoreRows,RowsLoan,RowLoan,DataLoan,and_assoc]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact stack.read.at_address (k := 80) (by decide) (by bv_omega)
  · exact stack.read.at_address (k := 88) (by decide) (by bv_omega)
  · exact stack.read.at_address (k := 64) (by decide) (by bv_omega)
  · exact stack.read.at_address (k := 72) (by decide) (by bv_omega)
  · exact stack.read.at_address (k := 48) (by decide) (by bv_omega)
  · exact stack.read.at_address (k := 56) (by decide) (by bv_omega)
  · exact stack.read.at_address (k := 32) (by decide) (by bv_omega)
  · exact stack.read.at_address (k := 40) (by decide) (by bv_omega)
  · exact stack.read.at_address (k := 16) (by decide) (by bv_omega)
  · exact stack.read.at_address (k := 24) (by decide) (by bv_omega)
  · exact stack.read.at_address (k := 0) (by decide) (by bv_omega)
  · exact stack.read.at_address (k := 8) (by decide) (by bv_omega)

end Discv5.Step.ARM64
