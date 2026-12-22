import ImportedProofs.Secp256k1Sign.StepTraversal
import ImportedProofs.Secp256k1Sign.StepResolveARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

def inScan (base : Word) (b : Stream) (s : State) (p n : Nat) :=
  s.pc = base+88 ∧ Walk s.mem.read8 (position s) (limit s) (eventCount s) b p n

structure Round (l : LinkLayout) (base : Word) (b : Stream) (s : State) (p n : Nat)
    (t : State) : Prop where
  read : ∀ j : Nat, j+8 ≤ n → j%8 = 0 →
    s.mem.canRead (position s + BitVec.ofNat 64 j) 8 = true
  replay : Resumed l base n (runDecoded (visitPath s b p n) s) t

variable {l : LinkLayout} {base : Word} {b : Stream} {s t : State} {p n : Nat}

theorem Round.result (h : Round l base b s p n t) (start : inScan base b s p n) :
    Retained s t n ∧ Resolved s t base b p n (head b p n) := by
  obtain ⟨k,v⟩ := visit s base start.1 start.2.toPending h.read
  exact resolve k v h.replay

def halt (l : LinkLayout) (base : Word) (b : Stream) (s : State) (p n : Nat) (t : State) :=
  Round l base b s p n t ∧ t.pc ≠ base+444

inductive more (l : LinkLayout) (base : Word) (b : Stream) (s : State) (p n : Nat) :
    Nat → State → Prop where
  | advance {u size kind} (h : Round l base b s p n u) (tag : head b p n = .item size kind)
      (pc : u.pc = base+444) (read : u.mem.canRead (position u) 8 = true) :
      more l base b s p n size.toNat (runDecoded nextCode u)

def counter (s : State) := (eventCount s).toNat
def failed (base : Word) (s : State) := s.pc = base+680 ∧ s.readReg64 .x0 = 3
def complete (base : Word) (s : State) := s.pc = base+460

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
  | advance h tag pc read =>
    obtain ⟨keep,res⟩ := h.result start
    rw [tag] at res
    obtain ⟨x,ip,_⟩ := res
    obtain ⟨atLoop,num,walk⟩ := advance_visit keep start.2 tag pc read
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

end Discv5.Step.ARM64
