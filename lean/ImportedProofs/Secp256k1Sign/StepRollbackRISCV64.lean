import ImportedProofs.Secp256k1Sign.StepSurveyRISCV64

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


open RecordBuild.Change (window)

def userByte (s : CPU) (i : Input) (q : Word) :=
  Within (s.reg 10) 245392 q ∨ Within (s.reg 14) i.capacity q

structure BeforeWrites (P : Word → Prop) (s : CPU) (i : Input) : Prop where
  kept : ∀ q, userByte s i q → P q
  stack : ∀ q, userByte s i q → RecordChange.RISCV64.Outside s q

theorem BeforeWrites.opening (g : BeforeWrites P s i) :
    Stable (userByte s i) s (opened s) := by
  intro q hq
  have step : Opened s (opened s) := open_frame s
  have keep := RecordChange.RISCV64.preserved s q (g.stack q hq)
  rw [(RecordChange.RISCV64.open_frame s).memory] at keep
  rw [step.memory]
  exact keep

/-- Both the state and the full action buffer are unchanged on rejection. -/
structure RolledBack (s t : CPU) (i : Input) : Prop where
  state : ∀ k < 245392, window t.mem.read8 (s.reg 10) k = window s.mem.read8 (s.reg 10) k
  actions : ∀ k < i.capacity, window t.mem.read8 (s.reg 14) k = window s.mem.read8 (s.reg 14) k

theorem Survey.unchanged (h : Survey P l base s t i)
    (g : BeforeWrites P s i)
    {v : CPU} (mem : v.mem = t.mem) : RolledBack s v i := by
  have eq : Stable (userByte s i) s v := by
    intro q hq
    rw [mem,h.saved _ (g.kept q hq)]
    exact g.opening q hq
  exact ⟨fun k hk => eq _ (.inl ⟨k,hk,rfl⟩),fun k hk => eq _ (.inr ⟨k,hk,rfl⟩)⟩

theorem Survey.rejected (h : Survey P l base s t i)
    (nonzero : i.check.status ≠ 0) (gp : t.reg 3 = s.reg 3) (tp : t.reg 4 = s.reg 4) :
    BeforeExit P l base s t i.check.status := by
  have failed := h.verdict
  refine ⟨?_,h.stack,?_,gp,tp,h.code,h.saved⟩
  all_goals
    cases test : i.check <;> rw [test] at failed nonzero
    · first | exact failed.1 | exact failed.2
    · first | exact failed.1 | exact failed.2
    · exact False.elim (nonzero rfl)

end Discv5.Step.RISCV64
