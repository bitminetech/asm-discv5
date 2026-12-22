import ImportedProofs.Secp256k1Sign.StepLocalTraceX86_64
import ImportedProofs.Secp256k1Sign.StepShortPairX86_64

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

open Crypto.Baseline (BorrowScope CallAccess EnvironmentAccess DataRace)

theorem LocalTrace.safe.concurrent {log : LocalTrace} {scope : BorrowScope}
    (h : log.safe scope) :
    ∀ rows ∈ log.blocks, ∀ row ∈ rows, ∀ d ∈ row.getD [],
      Crypto.Baseline.CallAccess scope (transfer d).event ∧
      ∀ peer, EnvironmentAccess scope peer → ¬DataRace (transfer d).event peer :=
  fun rows mem => (h rows mem).safe

namespace Example

def scope : BorrowScope where
  shared q := Within 393216#64 40 q ∨ Within 458752#64 24 q ∨ Within 917512#64 8 q
  exclusive q := Within 917432#64 80 q ∨ Within 524288#64 8 q ∨
    Within 131072#64 245392 q ∨ Within 589824#64 24 q

theorem disjoint (q : Word) (h : scope.shared q) : ¬scope.exclusive q := by
  intro ex
  rcases h with ⟨k,hk,rfl⟩ | ⟨k,hk,rfl⟩ | ⟨k,hk,rfl⟩ <;>
    rcases ex with ⟨n,hn,e⟩ | ⟨n,hn,e⟩ | ⟨n,hn,e⟩ | ⟨n,hn,e⟩ <;>
    have h := congrArg BitVec.toNat e <;>
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at h <;> omega

theorem loans (secret : Bool) : Loans scope (cpu secret) (input secret) := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro k hk
    apply Or.inl
    refine ⟨k,hk,?_⟩
    cases secret <;> rfl
  · intro k hk
    exact Or.inl (Or.inr (Or.inr ⟨k,hk,rfl⟩))
  · intro k hk
    exact Or.inr (Or.inr (Or.inl ⟨k,hk,rfl⟩))
  · intro room
    exact False.elim ((by decide : ¬65536 ≤ (8 : Nat)) room)
  · intro room
    exact False.elim ((by decide : ¬65536 ≤ (8 : Nat)) room)
  · intro room
    exact False.elim ((by decide : ¬65536 ≤ (8 : Nat)) room)
  · intro es ok
    rw [short] at ok
    contradiction

def LocalOutcome (secret : Bool) (log : LocalTrace) :=
  ∃ t x v tr, Observed held held held .linuxNode auth 2097152 (cpu secret) t x v (input secret) tr ∧
    localTrace (cpu secret) x (input secret) tr = log ∧ RolledBack (cpu secret) v (input secret)

theorem paired_local : ∃ log, LocalOutcome false log ∧ LocalOutcome true log ∧
    log.safe scope ∧ log.report.step.status = 1 := by
  obtain ⟨t,x,v,left,value,kept⟩ := witness false
  obtain ⟨t',x',v',right,value',kept'⟩ := witness true
  obtain ⟨tr,run⟩ := left.observe (permit false) (access false)
  obtain ⟨tr',run'⟩ := right.observe (permit true) (access true)
  have eq := run.local_same run' (permit false) (permit true) comparable
  exact ⟨_,⟨_,_,_,_,run,rfl,kept⟩,⟨_,_,_,_,run',eq.symm,kept'⟩,
    run.local_safe (permit false) (loans false),run.record.result.trans value⟩

end Example

end Discv5.Step.X86_64
