import ImportedProofs.Secp256k1Sign.StepSetupRowsX86_64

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
variable {scope : BorrowScope} {K L : Word → Prop} {x v z : Cpu} {tr : Report}

def callRows (stack : Word) : ReadRows := [some [⟨true,stack-8,8⟩]]

def setupRows (s : Cpu) : ReadRows :=
  clockRows s ++ callRows (s.regs.rsp - 72) ++ queueRows s.regs.r8 s.regs.rdx

theorem Seeded.setup_data (seed : Seeded L l A base t (clockEnd t) z i es)
    (h : Survey P l A base s t i) (a : Permit P L K l A base s i)
    (ok : i.check = .ready es) :
    cursorData (clockTest ++ clockStores) t ++ cursorData [branch l .reseed] (clockEnd t) ++ cursorData queueCode z =
      setupRows s := by
  rw [h.clock_data a ok,seed.queue_data_eq h a ok,call_data,seed.started.frame.stack,h.stack]
  rfl

structure CommitLoan (scope : BorrowScope) (s : Cpu) (i : Input) : Prop where
  survey : SurveyLoan scope s i
  clock : SpanLoan scope false s.regs.rsi 8
  prior : SpanLoan scope true (s.regs.rdi + 152) 8
  work : SpanLoan scope true s.regs.rcx 32
  output : SpanLoan scope true s.regs.r8 24

theorem SurveyLoan.push (h : SurveyLoan scope s i) :
    RowsLoan scope (callRows (s.regs.rsp - 72)) := by
  simp [callRows,RowsLoan,RowLoan,DataLoan]
  exact h.stack.at_address (k := 0) (by decide) (by bv_omega)

theorem CommitLoan.setup (h : CommitLoan scope s i) (ok : i.check = .ready es) :
    RowsLoan scope (setupRows s) := by
  unfold setupRows clockRows
  refine ((RowsLoan.append ?_ ?_).append h.survey.push).append ?_
  · unfold timeRows
    simp [RowsLoan,RowLoan,DataLoan]
    exact ⟨h.clock,h.prior.read⟩
  · simp [storeRows,RowsLoan,RowLoan,DataLoan]
    exact ⟨h.prior,h.work.slice 24 (by decide),h.work.slice 8 (by decide),h.work.slice 16 (by decide)⟩
  · simp [queueRows,RowsLoan,RowLoan,DataLoan]
    exact ⟨h.output.slice 8 (by decide),h.output.slice 16 (by decide),
      (h.survey.header ((ready_iff _ _).mp ok).1).slice 8 (by decide)⟩

end Discv5.Step.X86_64
