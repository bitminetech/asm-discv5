import ImportedProofs.Secp256k1Sign.StepVisitBoundX86_64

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

variable {tr : List OwnedKey.X86_64.Access} {xs : List Checkpoint} {logs : List (Option NameTrace)} {exec : Word → Prop}

theorem KeyRun.bound {auth : OwnedKey.X86_64.Authority}
    (one : KeyRun l base s t n auth tr) : tr.length ≤ 650 := by
  obtain ⟨_,_,done,bound⟩ := owned_terminates _ _ one.entry
  have pub : OwnedKey.X86_64.PublicEq (enter l .ownedKey base s) (enter l .ownedKey base s) :=
    ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩
  have eq := _root_.X86_64.discv5_owned_key.equal.publicTrace
    _ _ _ _ _ _ _ _ one.entry one.entry pub one.done done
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

theorem NamedWalk.limits (h : NamedWalk l exec base b s p n t xs logs) :
    (∀ c ∈ xs, c.instructions.length ≤ 42) ∧ (∀ a ∈ logs, NameLimit a) := by
  induction h with
  | last done log =>
    simp only [List.mem_singleton,forall_eq]
    exact ⟨visit_bound _ _ _ _,log.limit⟩
  | more _ _ _ log _ _ _ _ ih =>
    simp only [List.forall_mem_cons]
    exact ⟨⟨visit_bound _ _ _ _,ih.1⟩,log.limit,ih.2⟩

end Discv5.Step.X86_64
