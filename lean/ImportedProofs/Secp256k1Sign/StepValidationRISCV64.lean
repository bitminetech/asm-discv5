import ImportedProofs.Secp256k1Sign.StepAdvancePairRISCV64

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

structure Checkpoint where
  pc : Word
  cursor : Word
  limit : Word
  instructions : List Operation
  continuation : Word

def checkpoint (s : CPU) (b : Stream) (p n : Nat) (exit : Word) : Checkpoint :=
  ⟨s.pc,s.reg 22,s.reg 23,visitPath s b p n,exit⟩

theorem same_checkpoint {a d : Word}
    (left : inScan base b s p n) (right : inScan base b t p n)
    (limitEq : s.reg 23 = t.reg 23) (back : a = d) :
    checkpoint s b p n a = checkpoint t b p n d := by
  have cursor : s.reg 22 = t.reg 22 := by
    apply BitVec.eq_of_toNat_eq
    have ix := left.2.position
    have iy := right.2.position
    rw [limitEq] at ix
    omega
  rw [checkpoint,checkpoint,left.1,right.1,cursor,limitEq,back,same_visit left right]

inductive Validation (l : LinkLayout) (base : Word) (b : Stream) :
    CPU → Nat → Nat → CPU → List Checkpoint → Prop where
  | last {s p n t} (done : stopped l base b s p n t) :
      Validation l base b s p n t [checkpoint s b p n t.pc]
  | more {s p n k t v rest} (step : continued l base b s p n k t)
      (tail : Validation l base b t (p+k) (n-k) v rest) :
      Validation l base b s p n v (checkpoint s b p n (base+348) :: rest)

variable {x y : CPU} {k : Nat} {xs ys : List Checkpoint}

theorem record_validation
    (h : Traversal (stopped l base b) (continued l base b) s p n t k) :
    ∃ xs, Validation l base b s p n t xs ∧ xs.length = k := by
  induction h with
  | finish last => exact ⟨_,.last last,rfl⟩
  | next step _ ih =>
    obtain ⟨xs,trail,len⟩ := ih
    exact ⟨_,.more step trail,congrArg Nat.succ len⟩

theorem Validation.same (one : Validation l base b s p n x xs)
    (two : Validation l base b t p n y ys)
    (left : inScan base b s p n) (right : inScan base b t p n)
    (limitEq : s.reg 23 = t.reg 23) :
    xs = ys ∧ x.pc = y.pc := by
  induction one generalizing t y ys with
  | last done =>
    cases two with
    | last other =>
      have eq := done.1.1.same_exit other.1.1 left right
      exact ⟨congrArg (fun c => [c]) (same_checkpoint left right limitEq eq),eq⟩
    | more step _ => exact (done.no_step step left right).elim
  | more step _ ih =>
    cases two with
    | last done => exact (done.no_step step right left).elim
    | more after later =>
      obtain ⟨_,rfl₁,xNext,xStop⟩ := step.advance_info left
      obtain ⟨_,rfl₂,yNext,yStop⟩ := after.advance_info right
      cases rfl₁.trans rfl₂.symm
      obtain ⟨tail,exit⟩ := ih later xNext yNext (xStop.trans (limitEq.trans yStop.symm))
      exact ⟨congr (congrArg List.cons (same_checkpoint left right limitEq rfl)) tail,exit⟩

end Discv5.Step.RISCV64
