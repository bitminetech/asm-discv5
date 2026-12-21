import ImportedProofs.Secp256k1Sign.InitBuildInput

namespace Discv5.Init

open EthLibIdentity.Cryptography.Secp256k1 (Fn Point)
open RecordBuild (stateAt stateByte PublicationResult)
open RecordBuild.Change (Same StateBytes build_bytes)
open Discv5.Baseline (Address)
open Arm64 (Memory)

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
attribute [local irreducible] Point.mul RecordBuild.reference reference

structure Built (c : Config) (rc : Address) (bytes : StateBytes) : Prop where
  status : rc = BitVec.ofNat 64 (reference c).1
  success : rc = 0 → ∃ node, reference c = (0,some node) ∧ Same bytes (node.byte c)
  failure : rc ≠ 0 → reference c = (22,none) ∨ reference c = (23,none)

structure Effect (c : Config) (rc : Address) (before after : StateBytes) : Prop where
  status : rc = BitVec.ofNat 64 (reference c).1
  result : ∀ i < stateSize, after i = output c before i
  atomic : rc ≠ 0 → ∀ i < stateSize, after i = before i

variable {c : Config} {d : Fn} {rc p : Address} {m n : Memory}
    {bytes before after : StateBytes}

theorem built (ok : c.scalar = some d) (stageIn : Same (stateAt m p) (stage c d))
    (call : PublicationResult m n p rc (c.record d) c.key) : Built c rc (stateAt n p) := by
  have code : rc = BitVec.ofNat 64 (reference c).1 := by rw [link ok]; exact call.1
  refine ⟨code,?_,?_⟩
  · intro zero
    obtain ⟨wire,_,_,answer,_⟩ := call.2.2 zero
    refine ⟨start c d wire,by rw [link ok,answer]; rfl,?_⟩
    have done := (build_bytes call).2
    rw [answer] at done
    intro i hi
    rw [done i hi]
    simp only [Node.byte,if_pos (show i < prefixSize from hi)]
    change stateByte (stateAt m p) (some wire) i = stateByte (stage c d) (some wire) i
    simp only [stateByte,stageIn i hi]
  · intro bad
    rcases sign_outcomes ok with ⟨codes,empty⟩ | ⟨wire,success⟩
    · simp only [link ok,empty]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at codes
      rcases codes with x | x
      · rw [x]; exact .inl rfl
      · rw [x]; exact .inr rfl
    · exact (bad (call.1.trans (by rw [success]; rfl))).elim

theorem Effect.rollback (code : rc = BitVec.ofNat 64 (reference c).1) (failed : rc ≠ 0)
    (unchanged : ∀ i < stateSize, after i = before i) : Effect c rc before after := by
  have bad : (reference c).1 ≠ 0 := fun eq => failed (code.trans (by rw [eq]; rfl))
  exact ⟨code,by rw [Init.rollback bad]; exact unchanged,fun _ => unchanged⟩

theorem invalid_key (bad : c.scalar = none)
    (unchanged : ∀ i < stateSize, after i = before i) : Effect c 2 before after := by
  apply Effect.rollback _ (by decide) unchanged
  rw [reference,bad]
  rfl

theorem Built.publish (h : Built c rc bytes) (ok : rc = 0) (copy : Same after bytes)
    (clear : ∀ i, prefixSize ≤ i → i < stateSize → after i = 0) : Effect c 0 before after := by
  obtain ⟨node,answer,written⟩ := h.success ok
  refine ⟨ok.symm.trans h.status,?_,fun bad => (bad rfl).elim⟩
  intro i hi
  by_cases front : i < prefixSize
  · rw [(committed answer before).1,copy _ front,written _ front]
  · have back := Nat.le_of_not_lt front
    exact (clear i back hi).trans ((committed answer before).2 i back hi).symm

end Discv5.Init
