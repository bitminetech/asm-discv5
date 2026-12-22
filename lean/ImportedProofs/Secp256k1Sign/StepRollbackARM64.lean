import ImportedProofs.Secp256k1Sign.StepSurveyARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

open Crypto.HMACSHA256.ARM64 (writeWords_outside frameMem)
open RecordBuild.Change (window)

def userByte (s : State) (i : Input) (q : Word) :=
  Within (s.readReg64 .x0) 245392 q ∨ Within (s.readReg64 .x4) i.capacity q

structure BeforeWrites (P : Word → Prop) (s : State) (i : Input) : Prop where
  kept : ∀ q, userByte s i q → P q
  stack : ∀ q, userByte s i q → 96 ≤ (q - (s.sp - 96)).toNat

theorem BeforeWrites.opening (g : BeforeWrites P s i) (entry : Begin l base s) :
    Stable (userByte s i) s (opened s) := by
  intro q hq
  have step : Opened s (opened s) := open_frame s entry.frame
  rw [step.memory]
  exact Crypto.ARM64.Imported.read8_of_cell _ (writeWords_outside _ _ _ 12 _ (g.stack q hq))

/-- Both the state and the full action buffer are unchanged on rejection. -/
structure RolledBack (s t : State) (i : Input) : Prop where
  state : ∀ k < 245392, window t.mem.read8 (s.readReg64 .x0) k = window s.mem.read8 (s.readReg64 .x0) k
  actions : ∀ k < i.capacity, window t.mem.read8 (s.readReg64 .x4) k = window s.mem.read8 (s.readReg64 .x4) k

theorem Survey.unchanged (h : Survey P l base s t i)
    (g : BeforeWrites P s i) (entry : Begin l base s)
    {v : State} (mem : v.mem = t.mem) : RolledBack s v i := by
  have eq : Stable (userByte s i) s v := by
    intro q hq
    rw [mem,h.saved _ (g.kept q hq)]
    exact g.opening entry q hq
  exact ⟨fun k hk => eq _ (.inl ⟨k,hk,rfl⟩),fun k hk => eq _ (.inr ⟨k,hk,rfl⟩)⟩

theorem Survey.rejected (h : Survey P l base s t i)
    (nonzero : i.check.status ≠ 0) :
    BeforeExit P l base s t i.check.status := by
  have failed := h.verdict
  refine ⟨?_,h.stack,?_,h.live,h.code,h.saved⟩
  all_goals
    cases test : i.check <;> rw [test] at failed nonzero
    · first | exact failed.1 | exact failed.2
    · first | exact failed.1 | exact failed.2
    · exact False.elim (nonzero rfl)

end Discv5.Step.ARM64
