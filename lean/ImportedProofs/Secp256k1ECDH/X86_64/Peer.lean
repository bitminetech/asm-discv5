import ImportedProofs.Secp256k1ECDH.X86_64.LiftReturn

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Secp256k1LiftX (liftX montgomeryPoint)
open Secp256k1LiftX.X86_64 (outputPoint stackReserve outputRegion maxSteps)

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

def peerPoint (s : Cpu) := liftX (inputTag s) (inputX s)

structure PeerReady (s u : Cpu) : Prop where
  pc : u.rip = s.rip + (if (peerPoint s).isSome then 0x2f#64 else 0x135#64)
  stack : u.regs.get .rsp = s.regs.get .rsp - 344#64
  scalar : u.regs.get .rbp = s.regs.get .rsi
  dest : u.regs.get .r12 = s.regs.get .rdx
  live : u.ms = none
  code : u.regs.get .rax = if (peerPoint s).isSome then 0#64 else 5#64
  value : ∀ q, peerPoint s = some q → outputPoint (liftState s) u = montgomeryPoint q
  frame : ∀ p, ¬ (stackReserve (liftState s)).Contains p → ¬ (outputRegion (liftState s)).Contains p →
    u.mem.read p = (liftState s).mem.read p

def PeerTrace (s u : Cpu) (a : Authority) (events : List Event) : Prop :=
  ∃ t before, LiftReturned s t ∧ LiftTrace s t a before ∧ events = before ++ publicEvents dispatch t ∧
    u = execute dispatch t

private theorem ready {s t u : Cpu} (result : LiftReturned s t) (gate : Dispatched s.rip t u) :
    PeerReady s u := by
  have eq : (if t.regs.get .rax = 0 then some (outputPoint (liftState s) t) else none) =
      (peerPoint s).map montgomeryPoint := result.value
  have code : t.regs.get .rax = if (peerPoint s).isSome then 0#64 else 5#64 := by
    rcases result.status with zero | five
    · rw [if_pos zero] at eq
      cases opt : peerPoint s <;> simp [opt] at eq ⊢
      exact zero
    · rw [if_neg (by rw [five]; decide)] at eq
      cases opt : peerPoint s <;> simp [opt] at eq ⊢
      exact five
  refine ⟨?_, by rw [gate.regs, result.stack], by rw [gate.regs, result.scalar],
    by rw [gate.regs, result.savedOutput], gate.live, by rw [gate.regs, code], ?_, ?_⟩
  · rw [gate.pc, code]
    cases peerPoint s <;> simp
  · intro q valid
    have good : t.regs.get .rax = 0 := by rw [code, valid]; rfl
    rw [valid, if_pos good] at eq
    unfold outputPoint
    rw [gate.memory]
    exact Option.some.inj eq
  · intro p outside away
    rw [gate.memory]
    exact result.childFrame p outside away

theorem Entry.peer {s : Cpu} {a : Authority} (h : Entry s a)
    (authorityScope : ScopedAuthority (scope s) a) :
    ∃ u events, LinkedReplay (familyAt s.rip) a s events u ∧ PeerReady s u ∧
      events.length ≤ maxSteps + 15 ∧ PeerTrace s u a events := by
  obtain ⟨t, before, path, result, bound, trace⟩ := h.lift_return authorityScope
  have near := h.near 0x135 (by decide)
  have image := path.keeps_code (h.executable .wrapper) (h.code .wrapper)
  have data : DataGrants a dispatch t :=
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  have branch := dispatch_replay result.pc result.live near image (h.executable .wrapper) data
  have final := ready result (dispatch_effect result.pc result.live near)
  refine ⟨_, _, path.append branch, final, ?_, t, before, result, trace, rfl, rfl⟩
  rw [List.length_append, show (publicEvents dispatch t).length = 2 from rfl]
  omega

end Discv5.Imported.Secp256k1ECDH.X86_64
