import ImportedProofs.Secp256k1Sign.StepAdvancePairX86_64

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

structure Checkpoint where
  pc : Word
  cursor : Word
  limit : Word
  instructions : List Instr
  continuation : Word

def checkpoint (s : Cpu) (b : Stream) (p n : Nat) (exit : Word) : Checkpoint :=
  ⟨s.rip,position s,limit s,visitPath s b p n,exit⟩

theorem same_checkpoint {a d : Word}
    (left : inScan base b s p n) (right : inScan base b t p n)
    (limitEq : limit s = limit t) (back : a = d) :
    checkpoint s b p n a = checkpoint t b p n d := by
  have cursor : position s = position t := by
    apply BitVec.eq_of_toNat_eq
    have ix := left.2.position
    have iy := right.2.position
    rw [limitEq] at ix
    omega
  rw [checkpoint,checkpoint,left.1,right.1,cursor,limitEq,back,same_visit left right]

inductive Validation (l : LinkLayout) (exec : Word → Prop) (base : Word) (b : Stream) :
    Cpu → Nat → Nat → Cpu → List Checkpoint → Prop where
  | last {s p n t} (done : stopped l exec base b s p n t) :
      Validation l exec base b s p n t [checkpoint s b p n t.rip]
  | more {s p n k t v rest} (step : continued l exec base b s p n k t)
      (tail : Validation l exec base b t (p+k) (n-k) v rest) :
      Validation l exec base b s p n v (checkpoint s b p n (base+478) :: rest)

variable {x y : Cpu} {k : Nat} {xs ys : List Checkpoint} {exec : Word → Prop}

theorem record_validation
    (h : Traversal (stopped l exec base b) (continued l exec base b) s p n t k) :
    ∃ xs, Validation l exec base b s p n t xs ∧ xs.length = k := by
  induction h with
  | finish last => exact ⟨_,.last last,rfl⟩
  | next step _ ih =>
    obtain ⟨xs,trail,len⟩ := ih
    exact ⟨_,.more step trail,congrArg Nat.succ len⟩

theorem Validation.same (one : Validation l exec base b s p n x xs)
    (two : Validation l exec base b t p n y ys)
    (left : inScan base b s p n) (right : inScan base b t p n)
    (limitEq : limit s = limit t) :
    xs = ys ∧ x.rip = y.rip := by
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

end Discv5.Step.X86_64
