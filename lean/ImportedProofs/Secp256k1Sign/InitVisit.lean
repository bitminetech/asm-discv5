import ImportedProofs.Secp256k1Sign.InitControl

namespace Discv5.Init

open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.Baseline (Address)

set_option maxRecDepth 32000
set_option maxHeartbeats 2400000
attribute [local irreducible] reference RecordBuild.reference

def keyStatus (c : Config) : Address := if c.scalar.isSome then 0 else 4
def code (c : Config) : Address := BitVec.ofNat 64 (reference c).1

theorem code_zero {c : Config} : code c = 0 ↔ (reference c).1 = 0 := by
  unfold code
  rcases outcomes c with ⟨h,_⟩ | ⟨d,_,h|h|⟨_,h,_⟩⟩ <;> rw [h] <;> dsimp only <;> decide

theorem selected {c : Config} {d : Fn} (ok : c.scalar = some d) :
    route c = if code c = 0 then .published else .failed := by
  simp only [route,ok,code_zero,Option.isSome_some,if_true]

theorem Public.codes {a b : Config} (h : Public a b) :
    keyStatus a = keyStatus b ∧ code a = code b := by
  rw [keyStatus,keyStatus,h.validity,code,code,h.status]
  exact ⟨rfl,rfl⟩

def beforeKey : Block → Bool
  | .args .stage | .call .stage | .args .publicKey | .call .publicKey | .checkKey => true
  | _ => false

theorem beforeKey_iff (b : Block) : beforeKey b = true ↔ b ∈ opening := by
  cases b <;> first | decide +kernel | rename_i e; cases e <;> decide +kernel

theorem body_excludes (b : Block) (h : b ∈ body) :
    beforeKey b = false ∧ b ≠ .exit ∧ b ≠ .rejectKey := by
  revert h
  cases b <;> first | decide +kernel | rename_i e; cases e <;> decide +kernel

theorem publication_excludes (b : Block) (h : b ∈ publication) :
    beforeKey b = false ∧ b ∉ body ∧ b ≠ .exit := by
  revert h
  cases b <;> first | decide +kernel | rename_i e; cases e <;> decide +kernel

end Discv5.Init
