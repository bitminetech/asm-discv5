import ImportedProofs.Secp256k1Sign.StepRowLoanRISCV64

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
variable {scope : BorrowScope} {K L : Word → Prop} {x v : CPU}

structure SurveyLoan (scope : BorrowScope) (s : CPU) (i : Input) : Prop where
  stack : SpanLoan scope true (s.reg 2 - 112) 112
  scratch : SpanLoan scope false (s.reg 13) 8
  header : 65536 ≤ i.scratch → SpanLoan scope false (s.reg 12) 24
  stream : 65536 ≤ i.scratch → SpanLoan scope false (start (testedScratch s)) i.count
  actions : 65536 ≤ i.scratch → SpanLoan scope false (s.reg 14) 8

theorem SurveyLoan.save (h : SurveyLoan scope s i) : RowsLoan scope (saveRows (s.reg 2)) := by
  have stack := h.stack
  simp [saveRows,savedRegs, List.replicate_succ,RowsLoan,RowLoan,DataLoan]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
  · exact stack.at_address (k := 96) (by decide) (by bv_omega)

theorem SurveyLoan.restore (h : SurveyLoan scope s i) :
    RowsLoan scope (restoreRows (s.reg 2 - 112)) := by
  have stack := h.stack
  simp [restoreRows,savedRegs,RowsLoan,RowLoan,DataLoan]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact stack.read.at_address (k := 0) (by decide) (by bv_omega)
  · exact stack.read.at_address (k := 8) (by decide) (by bv_omega)
  · exact stack.read.at_address (k := 16) (by decide) (by bv_omega)
  · exact stack.read.at_address (k := 24) (by decide) (by bv_omega)
  · exact stack.read.at_address (k := 32) (by decide) (by bv_omega)
  · exact stack.read.at_address (k := 40) (by decide) (by bv_omega)
  · exact stack.read.at_address (k := 48) (by decide) (by bv_omega)
  · exact stack.read.at_address (k := 56) (by decide) (by bv_omega)
  · exact stack.read.at_address (k := 64) (by decide) (by bv_omega)
  · exact stack.read.at_address (k := 72) (by decide) (by bv_omega)
  · exact stack.read.at_address (k := 80) (by decide) (by bv_omega)
  · exact stack.read.at_address (k := 88) (by decide) (by bv_omega)
  · exact stack.read.at_address (k := 96) (by decide) (by bv_omega)

end Discv5.Step.RISCV64
