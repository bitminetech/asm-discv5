import ImportedProofs.Secp256k1Sign.StepVisitBoundARM64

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

variable {tr : List OwnedKey.ARM64.Access} {xs : List Checkpoint} {logs : List (Option NameTrace)}

theorem KeyRun.bound
    (one : KeyRun l base s t n tr) : tr.length ≤ 650 := by
  obtain ⟨_,_,done,bound⟩ := owned_terminates _ one.entry
  have pub : OwnedKey.ARM64.PublicEq (keyEntry l base s) (keyEntry l base s) :=
    ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩
  have eq := _root_.ARM64.discv5_owned_key.equal.publicTrace
    _ _ _ _ _ _ one.entry one.entry pub one.done done
  rw [eq]
  exact bound.trans (by decide)

def NameLimit (a : Option NameTrace) : Prop :=
  match a with
  | none => True
  | some (tr,ops) => tr.length ≤ 650 ∧ ops.length ≤ 5 ∧ CursorBlock 0 ops

theorem NameLog.limit {a} (h : NameLog l base n s t a) : NameLimit a := by
  cases h with
  | skip => exact True.intro
  | call _ child => exact ⟨child.bound,resume_bound _,key_reads _⟩

theorem NamedWalk.limits (h : NamedWalk l base b s p n t xs logs) :
    (∀ c ∈ xs, c.instructions.length ≤ 42) ∧ (∀ a ∈ logs, NameLimit a) := by
  induction h with
  | last done log =>
    simp only [List.mem_singleton,forall_eq]
    exact ⟨visit_bound _ _ _ _,log.limit⟩
  | more _ _ _ log _ _ _ _ ih =>
    simp only [List.forall_mem_cons]
    exact ⟨⟨visit_bound _ _ _ _,ih.1⟩,log.limit,ih.2⟩

end Discv5.Step.ARM64
