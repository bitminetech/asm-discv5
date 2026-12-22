import ImportedProofs.Secp256k1Sign.StepSurveyX86_64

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

open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_memory frame_saved_outside)
open RecordBuild.Change (window)

def userByte (s : Cpu) (i : Input) (q : Word) :=
  Within s.regs.rdi 245392 q ∨ Within s.regs.r8 i.capacity q

structure BeforeWrites (P : Word → Prop) (s : Cpu) (i : Input) : Prop where
  kept : ∀ q, userByte s i q → P q
  stack : ∀ q, userByte s i q → 48 ≤ (q - savedBase s).toNat

theorem BeforeWrites.opening (g : BeforeWrites P s i) (entry : Begin l A base s) :
    Stable (userByte s i) s (opened s) := by
  intro q hq
  have step : Opened s (opened s) := open_frame s entry.live
  rw [step.memory,← frame_saved_memory .entry]
  exact frame_saved_outside .entry s q (g.stack q hq)

/-- Both the state and the full action buffer are unchanged on rejection. -/
structure RolledBack (s t : Cpu) (i : Input) : Prop where
  state : ∀ k < 245392, window t.mem.read s.regs.rdi k = window s.mem.read s.regs.rdi k
  actions : ∀ k < i.capacity, window t.mem.read s.regs.r8 k = window s.mem.read s.regs.r8 k

theorem Survey.unchanged (h : Survey P l A base s t i)
    (g : BeforeWrites P s i) (entry : Begin l A base s)
    {v : Cpu} (mem : v.mem = t.mem) : RolledBack s v i := by
  have eq : Stable (userByte s i) s v := by
    intro q hq
    rw [mem,h.saved _ (g.kept q hq)]
    exact g.opening entry q hq
  exact ⟨fun k hk => eq _ (.inl ⟨k,hk,rfl⟩),fun k hk => eq _ (.inr ⟨k,hk,rfl⟩)⟩

theorem Survey.rejected (h : Survey P l A base s t i)
    (nonzero : i.check.status ≠ 0) :
    BeforeExit P l A base s t i.check.status := by
  have failed := h.verdict
  refine ⟨?_,h.stack,?_,h.live,h.code,h.saved⟩
  all_goals
    cases test : i.check <;> rw [test] at failed nonzero
    · first | exact failed.1 | exact failed.2
    · first | exact failed.1 | exact failed.2
    · exact False.elim (nonzero rfl)

end Discv5.Step.X86_64
