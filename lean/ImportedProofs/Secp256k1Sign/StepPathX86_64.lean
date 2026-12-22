import ImportedProofs.Secp256k1Sign.StepRollbackX86_64
import ImportedProofs.Secp256k1Sign.StepWorkX86_64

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

variable {K L : Word → Prop} {x v y z : Cpu}

structure Permit (P L K : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word)
    (s : Cpu) (i : Input) : Prop where
  entry : Begin l A base s
  survey : SurveyAccess P l A base s i
  privateStack : HeldStack K s
  retained : ∀ q, K q → P q
  borrowed : BeforeWrites P s i
  reject : ∀ t, Survey P l A base s t i → i.check.status ≠ 0 → ExitAccess A s t
  commit : ∀ t es, Survey P l A base s t i → i.check = .ready es →
    CommitGrant P L K l A base s t i es
  release : ∀ t es v y z, Survey P l A base s t i → i.check = .ready es →
    Committed L K l A base t v y z i es → ExitAccess A s (success z)

/-- A successful path must include every dispatch and the final timer and wakeup calls.
    A rejected path proceeds directly from validation to the epilogue. -/
inductive BodyRun (L K : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (i : Input)
    (t : Cpu) : Cpu → Prop where
  | reject (failed : i.check.status ≠ 0) : BodyRun L K l A base i t t
  | commit {es v y z} (ready : i.check = .ready es)
      (path : Committed L K l A base t v y z i es) :
      BodyRun L K l A base i t (success z)

structure Completed (P L K : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word)
    (s t x v : Cpu) (i : Input) : Prop where
  survey : Survey P l A base s t i
  body : BodyRun L K l A base i t x
  exit : Exited l A base s x v i.check.status

theorem Permit.complete (a : Permit P L K l A base s i) :
    ∃ t x v, Completed P L K l A base s t x v i := by
  obtain ⟨t,h⟩ := a.entry.survey a.survey
  by_cases failed : i.check.status ≠ 0
  · have stack : HeldStack P s := fun k hk => a.retained _ (a.privateStack k hk)
    have before := h.rejected failed
    exact ⟨t,t,restored t,h,.reject failed,before.close a.entry stack (a.reject t h failed)⟩
  have ready : ∃ es, i.check = .ready es := by
    cases e : i.check with
    | ready es => exact ⟨es,rfl⟩
    | _ => simp [e,Verdict.status] at failed
  obtain ⟨es,ok⟩ := ready
  obtain ⟨v,y,z,c⟩ := h.commit a.entry a.survey ok (a.commit t es h ok)
  have before := c.returning h a.retained
  have exit := before.close a.entry a.privateStack (a.release t es v y z h ok c)
  refine ⟨t,success z,restored (success z),h,.commit ok c,?_⟩
  rw [ok]
  exact exit

theorem Completed.rollback (h : Completed P L K l A base s t x v i)
    (a : Permit P L K l A base s i) (failed : i.check.status ≠ 0) :
    RolledBack s v i := by
  have exit := h.exit
  cases h.body with
  | reject => exact h.survey.unchanged a.borrowed a.entry exit.memory
  | commit ok _ => rw [ok] at failed; exact False.elim (failed rfl)

end Discv5.Step.X86_64
