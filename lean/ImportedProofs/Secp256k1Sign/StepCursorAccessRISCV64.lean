import ImportedProofs.Secp256k1Sign.StepInspectionRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.Reseed.RISCV64 (WrapperFetchPermission)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

variable {initial u v : CPU} {total : Nat}

def VerifiedBlock (l : LinkLayout) (base : Word) (s : CPU) (ops : List Operation) (t : CPU) :=
  Run l base s ops t ∧ (∃ block : List Site, block.length = ops.length ∧ LogicalLocalPath l base s block t)

/-- Permissions for the cursor loads, the optional call, and the two exits of a round.
    Only prefixes reached by advancing over actual well-formed items are in scope. -/
structure CursorAccess (l : LinkLayout) (base : Word) (b : Stream) (initial : CPU) (total : Nat) : Prop where
  visit : ∀ {s p n}, Reached l base b initial total s p n →
    Ready (visitPath s b p n) s
  resume : ∀ {s p n}, Reached l base b initial total s p n →
    let v := (execute (visitPath s b p n) s)
    v.pc = base+300 → ∀ {u p' layout m out trace}, KeyRun l base v u n p' layout m out trace →
      Ready (keyPath (u.reg 10)) u
  advance : ∀ {s p n u}, Reached l base b initial total s p n →
    Round l base b s p n u → u.pc = base+348 → Ready (nextCode.map ordinary) u
  finish : ∀ {s p n u}, Reached l base b initial total s p n →
    halt l base b s p n u → Ready (capacityOps base u) u

inductive CheckedResume (l : LinkLayout) (base : Word) (n : Nat) (s : CPU) : CPU → Prop where
  | skip (other : s.pc ≠ base+300) : CheckedResume l base n s s
  | call {u p layout m out trace} (pc : s.pc = base+300)
      (even : s.pc.toNat % 2 = 0) (exec : WrapperFetchPermission s)
      (bits : instructionBits s.mem s.pc = (callSite l .ownedKey).encoding.fetchResult)
      (child : KeyRun l base s u n p layout m out trace)
      (linked : u = projection layout out (entryState l .ownedKey base s))
      (resume : VerifiedBlock l base u (keyPath (u.reg 10)) (keyResume u)) :
      CheckedResume l base n s (keyResume u)

structure CheckedRound (l : LinkLayout) (base : Word) (b : Stream) (s : CPU) (p n : Nat) (t : CPU) : Prop where
  visit : VerifiedBlock l base s (visitPath s b p n) (execute (visitPath s b p n) s)
  tail : CheckedResume l base n (execute (visitPath s b p n) s) t

theorem CursorAccess.round (g : CursorAccess l base b initial total)
    (reached : Reached l base b initial total s p n) (h : RoundRun l base b s p n t) :
    CheckedRound l base b s p n t := by
  refine ⟨⟨h.visit,(h.visit.replay (g.visit reached)).1⟩,?_⟩
  cases h.tail with
  | skip other => exact .skip other
  | call pc even fetch bits child linked resume =>
    have ready := g.resume reached pc child
    exact .call pc even fetch bits child linked ⟨resume,(resume.replay ready).1⟩

end Discv5.Step.RISCV64
