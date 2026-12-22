import ImportedProofs.Secp256k1Sign.StepTraversal
import ImportedProofs.Secp256k1Sign.StepResolveRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

def inScan (base : Word) (b : Stream) (s : CPU) (p n : Nat) :=
  s.pc = base+68 ∧ Walk s.mem.read8 (s.reg 22) (s.reg 23) (s.reg 24) b p n

structure Round (l : LinkLayout) (base : Word) (b : Stream) (s : CPU) (p n : Nat)
    (t : CPU) : Prop where
  replay : Resumed l base n (execute (visitPath s b p n) s) t

variable {l : LinkLayout} {base : Word} {b : Stream} {s t : CPU} {p n : Nat}

theorem Round.result (h : Round l base b s p n t) (start : inScan base b s p n) :
    Retained s t n ∧ Resolved s t base b p n (head b p n) := by
  obtain ⟨k,v⟩ := visit s base start.1 start.2.toPending
  exact resolve k v h.replay

def halt (l : LinkLayout) (base : Word) (b : Stream) (s : CPU) (p n : Nat) (t : CPU) :=
  Round l base b s p n t ∧ t.pc ≠ base+348

inductive more (l : LinkLayout) (base : Word) (b : Stream) (s : CPU) (p n : Nat) :
    Nat → CPU → Prop where
  | advance {u size kind} (h : Round l base b s p n u) (tag : head b p n = .item size kind)
      (pc : u.pc = base+348) :
      more l base b s p n size.toNat (execute (nextCode.map ordinary) u)

def counter (s : CPU) := (s.reg 24).toNat
def failed (base : Word) (s : CPU) := s.pc = base+530 ∧ s.reg 10 = 3
def complete (base : Word) (s : CPU) := s.pc = base+358

theorem halt_result (start : inScan base b s p n) (h : halt l base b s p n t) :
    (scan b p n = none ∧ failed base t) ∨
    (scan b p n = some [] ∧ complete base t ∧ counter t = counter s) := by
  obtain ⟨k,res⟩ := h.1.result start
  cases choice : head b p n with
  | done =>
    rw [choice] at res
    exact .inr ⟨res.2.2,res.1,congrArg BitVec.toNat k.count⟩
  | malformed =>
    rw [choice] at res
    exact .inl ⟨res.2.2,res.1,res.2.1⟩
  | item size kind =>
    rw [choice] at res
    obtain ⟨x,pc,err⟩ := res
    split at pc
    · exact (h.2 pc).elim
    next bad =>
      exact .inl ⟨by rw [x.scan,if_neg bad],pc,err⟩

theorem more_result {k : Nat} (start : inScan base b s p n) (h : more l base b s p n k t) :
    16 ≤ k ∧ k ≤ n ∧ inScan base b t (p+k) (n-k) ∧ counter t = counter s+1 ∧
      scan b p n = (scan b (p+k) (n-k)).map (event b p :: ·) := by
  cases h with
  | advance h tag pc =>
    obtain ⟨keep,res⟩ := h.result start
    rw [tag] at res
    obtain ⟨x,ip,_⟩ := res
    obtain ⟨atLoop,num,walk⟩ := advance_visit keep start.2 tag pc
    refine ⟨x.enough,x.fits,⟨atLoop,walk⟩,num,?_⟩
    rw [x.scan]
    split
    · rfl
    next bad =>
      rw [if_neg bad] at ip
      bv_omega

theorem scan_result {visits : Nat}
    (path : Traversal (halt l base b) (more l base b) s p n t visits)
    (start : inScan base b s p n) :
    visits ≤ n/16+1 ∧
    match scan b p n with
    | none => failed base t
    | some es => complete base t ∧ counter t = counter s + es.length ∧ visits = es.length+1 :=
  Traversal.result (inScan base b) counter (failed base) (complete base)
    (fun _ _ _ _ => halt_result) (fun _ _ _ _ _ => more_result) path start

end Discv5.Step.RISCV64
