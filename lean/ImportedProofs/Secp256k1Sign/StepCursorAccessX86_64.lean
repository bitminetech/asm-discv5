import ImportedProofs.Secp256k1Sign.StepInspectionX86_64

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

variable {initial u v : Cpu} {total : Nat}

def VerifiedBlock (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (s : Cpu) (ops : List Instr) (t : Cpu) :=
  Run l A.executable base s ops t ∧ (∃ tr, Replay A s ops tr t)

/-- Permissions for the cursor loads, the optional call, and the two exits of a round.
    Only prefixes reached by advancing over actual well-formed items are in scope. -/
structure CursorAccess (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (b : Stream) (initial : Cpu) (total : Nat) : Prop where
  visit : ∀ {s p n}, Reached l base b initial total s p n →
    DataGrants A (visitPath s b p n) s
  slot : ∀ {s p n}, Reached l base b initial total s p n →
    let v := (execute (visitPath s b p n) s)
    v.rip = base+406 → (∀ k < 8, let a := v.regs.rsp-8 + BitVec.ofNat 64 k
      canonical a = true ∧ A.writable a)
  resume : ∀ {s p n}, Reached l base b initial total s p n →
    let v := (execute (visitPath s b p n) s)
    v.rip = base+406 → ∀ {u auth trace}, KeyRun l base v u n auth trace →
      DataGrants A (keyPath u.regs.rax) u
  advance : ∀ {s p n u}, Reached l base b initial total s p n →
    Round l base b s p n u → u.rip = base+478 → DataGrants A nextCode u
  finish : ∀ {s p n u}, Reached l base b initial total s p n →
    halt l base b s p n u → DataGrants A (capacityOps base u) u

inductive CheckedResume (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (n : Nat) (s : Cpu) : Cpu → Prop where
  | skip (other : s.rip ≠ base+406) : CheckedResume l A base n s s
  | call {u auth trace} (pc : s.rip = base+406)
      (fetch : Fetched A.executable s (branch l .ownedKey))
      (launch : step (branch l .ownedKey) s = enter l .ownedKey base s)
      (child : KeyRun l base s u n auth trace)
      (slot : (∀ k < 8, let a := s.regs.rsp-8 + BitVec.ofNat 64 k
      canonical a = true ∧ A.writable a))
      (resume : VerifiedBlock l A base u (keyPath u.regs.rax) (keyResume u)) :
      CheckedResume l A base n s (keyResume u)

structure CheckedRound (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (b : Stream) (s : Cpu) (p n : Nat) (t : Cpu) : Prop where
  visit : VerifiedBlock l A base s (visitPath s b p n) (execute (visitPath s b p n) s)
  tail : CheckedResume l A base n (execute (visitPath s b p n) s) t

theorem CursorAccess.round (g : CursorAccess l A base b initial total) (sep : ∀ q, A.executable q → ¬ A.writable q)
    (reached : Reached l base b initial total s p n) (h : RoundRun l A.executable base b s p n t) :
    CheckedRound l A base b s p n t := by
  refine ⟨⟨h.visit,(h.visit.replay A rfl sep (g.visit reached)).1⟩,?_⟩
  cases h.tail with
  | skip other => exact .skip other
  | call pc fetch launch child resume =>
    have ready := g.resume reached pc child
    exact .call pc fetch launch child (g.slot reached pc) ⟨resume,(resume.replay A rfl sep ready).1⟩

end Discv5.Step.X86_64
