import ImportedProofs.Secp256k1Sign.StepTraversal
import ImportedProofs.Secp256k1Sign.StepResolveX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

def inScan (base : Word) (b : Stream) (s : Cpu) (p n : Nat) :=
  s.rip = base+77 ∧ Walk s.mem.read (position s) (limit s) (eventCount s) b p n

structure Round (l : LinkLayout) (base : Word) (b : Stream) (s : Cpu) (p n : Nat)
    (t : Cpu) : Prop where
  live : s.ms = none
  bad : canonical (base+710) = true
  ok : canonical (base+478) = true
  port : canonical (base+314) = true
  safe : Destinations base
  full : canonical (base+491) = true
  replay : Resumed l base n (execute (visitPath s b p n) s) t

variable {l : LinkLayout} {base : Word} {b : Stream} {s t : Cpu} {p n : Nat}

theorem Round.result (h : Round l base b s p n t) (start : inScan base b s p n) :
    Retained s t n ∧ Resolved s t base b p n (head b p n) := by
  obtain ⟨k,v⟩ := visit s base start.1 start.2.toPending h.live h.bad h.ok h.port h.safe h.full
  exact resolve k v h.replay

def halt (l : LinkLayout) (base : Word) (b : Stream) (s : Cpu) (p n : Nat) (t : Cpu) :=
  Round l base b s p n t ∧ t.rip ≠ base+478

inductive more (l : LinkLayout) (base : Word) (b : Stream) (s : Cpu) (p n : Nat) :
    Nat → Cpu → Prop where
  | advance {u size kind} (h : Round l base b s p n u) (tag : head b p n = .item size kind)
      (pc : u.rip = base+478) (live : u.ms = none) (back : canonical (base+77) = true)
      (apart : separated u n) :
      more l base b s p n size.toNat (execute nextCode u)

def counter (s : Cpu) := (eventCount s).toNat
def failed (base : Word) (s : Cpu) := s.rip = base+710 ∧ s.regs.rax = 3
def complete (base : Word) (s : Cpu) := s.rip = base+491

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
  | advance h tag pc live back apart =>
    obtain ⟨keep,res⟩ := h.result start
    rw [tag] at res
    obtain ⟨x,ip,_⟩ := res
    obtain ⟨atLoop,num,walk⟩ := advance_visit keep start.2 tag pc live back apart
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

end Discv5.Step.X86_64
