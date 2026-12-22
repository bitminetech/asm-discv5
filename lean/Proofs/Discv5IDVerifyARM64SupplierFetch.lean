import Proofs.Discv5IDVerifyARM64Supplier
import Proofs.Discv5IDVerifyARM64FirstReturn

namespace Discv5.IDVerify.Supplier.ARM64

open Arm64
open Crypto.Baseline (BorrowScope)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.Secp256k1.Verify.ARM64 (Interleaved Call PublicCall borrowScope stepBound)
open Discv5.IDVerify.ARM64 (FetchedTrace program wrapper_eval LinkLayout)
open Discv5.Hash.ARM64 (stationary)

set_option maxRecDepth 26000
set_option maxHeartbeats 3800000

variable {base pc : BitVec 64} {layout : LinkLayout} {s t : State}
  {scope : BorrowScope} {tick : Nat} {events : List InstructionObservation}

theorem linked_fetch {Image : Type} {images : Image → Program}
    (run : LinkedSchedule images (stationary scope) tick s events t) :
    FetchedTrace (program pc layout) s events t := by
  induction run with
  | nil => exact .nil _
  | @step k x y op routine rest allowed live checked fetched _ _ _ ih =>
    change x.status = .Running at live
    change (images routine).fetchMem x.mem x.pc = some op at fetched
    have raw : (program pc layout).fetchMem x.mem x.pc = some op := by
      unfold Program.fetchMem at fetched ⊢
      change (if false then none else _) = some op
      simp only [Bool.false_eq_true,if_false]
      split at fetched
      · contradiction
      · exact fetched
    exact .cons allowed live raw ((wrapper_eval pc layout op x).symm ▸ ih)

/-- Flatten the supplier's six linked schedules into the instruction
    observations fetched by the enclosing identity caller. -/
theorem fetch (run : Interleaved base (stationary scope) tick s events t) :
    FetchedTrace (program pc layout) s events t := by
  induction run with
  | empty => exact .nil _
  | join _ _ ih jh => exact ih.append jh
  | parent h | product h | lift h | combine h | inverse h | field h => exact linked_fetch h

structure Native (pc : BitVec 64) (layout : LinkLayout) (c : Call base) (i : Input)
    (events : List InstructionObservation) (t : State) : Prop where
  path : FetchedTrace (program pc layout) c.cpu events t
  answer : Writes c.cpu.mem t.mem (c.cpu.readReg64 .x3) (t.readReg64 .x0) i
  returned : t.pc = c.cpu.readReg64 .lr
  published : Crypto.Secp256k1.Verify.ARM64.Published base c.cpu t
  bound : events.length ≤ stepBound
  allowed : ∀ e ∈ events, Crypto.Baseline.CallAccess (borrowScope base c.cpu) (observedAccessEvent e)

theorem native {c : Call base} {i : Input} {out}
    (data : Inputs c i)
    (run : c.Execution (stationary (borrowScope base c.cpu)) events out) :
    Native pc layout c i events out.cpu :=
  ⟨fetch run.2.1,answer data run,run.2.2.1.1.pc,run.2.2.1.1,run.2.2.2.1,run.2.2.2.2⟩

theorem Native.first {c : Call base} {i : Input} (h : Native pc layout c i events t)
    (off : ¬ (borrowScope base c.cpu).protected (c.cpu.readReg64 .lr)) :
    ∀ e ∈ events, e.pc ≠ c.cpu.readReg64 .lr := by
  intro e he eq
  apply off
  apply (h.allowed e he).1
  exact .inl ⟨0,by decide,by simp [eq]⟩

theorem native_pair (pc : BitVec 64) (layout : LinkLayout) (c d : Call base)
    {i j : Input} (a : Inputs c i) (b : Inputs d j) (same : PublicCall c.cpu d.cpu) :
    ∃ x y trace, Native pc layout c i trace x ∧ Native pc layout d j trace y := by
  obtain ⟨x,y,tr,p,q⟩ := c.paired d (stationary _) (stationary _) same
  exact ⟨_,_,tr,native a p,native b q⟩

end Discv5.IDVerify.Supplier.ARM64
