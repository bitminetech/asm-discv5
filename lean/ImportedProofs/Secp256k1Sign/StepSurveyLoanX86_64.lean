import ImportedProofs.Secp256k1Sign.StepRowLoanX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word} {A : Crypto.Baseline.Authority}

open Crypto.ARM64.Imported (DataAccess)
open Crypto.Poly1305.X86_64 (localAccesses)

open Crypto.Baseline (BorrowScope)
variable {scope : BorrowScope} {K L : Word → Prop} {x v : Cpu}

structure SurveyLoan (scope : BorrowScope) (s : Cpu) (i : Input) : Prop where
  stack : SpanLoan scope true (s.regs.rsp - 80) 80
  link : SpanLoan scope false s.regs.rsp 8
  scratch : SpanLoan scope false s.regs.rcx 8
  header : 65536 ≤ i.scratch → SpanLoan scope false s.regs.rdx 24
  stream : 65536 ≤ i.scratch → SpanLoan scope false (start (testedScratch s)) i.count
  actions : 65536 ≤ i.scratch → SpanLoan scope false s.regs.r8 8

theorem SurveyLoan.save (h : SurveyLoan scope s i) : RowsLoan scope (saveRows (s.regs.rsp)) := by
  have stack := h.stack
  unfold saveRows
  refine RowsLoan.append ?_ (.empty _)
  simp [savedRows,Crypto.HMACSHA256.X86_64.saveSlots,RowsLoan,RowLoan,DataLoan]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact stack.at_address (k := 72) (by decide) (by bv_omega)
  · exact stack.at_address (k := 64) (by decide) (by bv_omega)
  · exact stack.at_address (k := 56) (by decide) (by bv_omega)
  · exact stack.at_address (k := 48) (by decide) (by bv_omega)
  · exact stack.at_address (k := 40) (by decide) (by bv_omega)
  · exact stack.at_address (k := 32) (by decide) (by bv_omega)

theorem SurveyLoan.restore (h : SurveyLoan scope s i) :
    RowsLoan scope (restoreRows (s.regs.rsp - 72)) := by
  have stack := h.stack
  simp [restoreRows,popRows,Crypto.HMACSHA256.X86_64.returnSlots,RowsLoan,RowLoan,DataLoan]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact stack.read.at_address (k := 32) (by decide) (by bv_omega)
  · exact stack.read.at_address (k := 40) (by decide) (by bv_omega)
  · exact stack.read.at_address (k := 48) (by decide) (by bv_omega)
  · exact stack.read.at_address (k := 56) (by decide) (by bv_omega)
  · exact stack.read.at_address (k := 64) (by decide) (by bv_omega)
  · exact stack.read.at_address (k := 72) (by decide) (by bv_omega)
  · convert h.link using 1; bv_omega

end Discv5.Step.X86_64
