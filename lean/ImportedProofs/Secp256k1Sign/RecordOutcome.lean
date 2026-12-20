import ImportedProofs.Secp256k1Sign.RecordResult

namespace Discv5.RecordBuild

open Arm64 (Memory)
open Discv5.Baseline (Address)
open Discv5.Imported.Secp256k1Sign.Supplier (report status)
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000
attribute [local irreducible] signature digest signRecord build

theorem outcomes (x : Input) (sk : Vector UInt8 32) :
    ((reference x sk).1 ∈ [2,4,22,23] ∧ (reference x sk).2 = none) ∨
    ∃ wire, reference x sk = (0,some wire) := by
  unfold reference
  split
  · left;decide
  split
  · rename_i small
    cases build x ⟨ofBytesBE sk.toList,small⟩ with
    | error e => cases e <;> left <;> simp [report,status]
    | ok out =>
      cases out with
      | none => left;decide
      | some bs => exact .inr ⟨bs,rfl⟩
  · left;decide

attribute [local irreducible] reference

def PublicationResult (m n : Memory) (base rc : Address) (x : Input) (sk : Vector UInt8 32) : Prop :=
  rc = BitVec.ofNat 64 (reference x sk).1 ∧
  (rc ≠ 0 → (reference x sk).1 ∈ [2,4,22,23] ∧
    ∀ j < 2096, stateAt n base j = stateAt m base j) ∧
  (rc = 0 → ∃ (wire : ByteArray) (d : Fn) (sig : ByteArray),
    reference x sk = (0,some wire) ∧ wire.size ≤ 300 ∧ (payload x).length ≤ 231 ∧
    d.val = ofBytesBE sk.toList ∧ signRecord x d = .ok sig ∧ sig.size = 64 ∧
    (x.record sig).encode = .ok wire ∧
    (∀ i : Fin 8, stateAt n base (184 + i.val) = BitVec.ofNat 8 (wire.size >>> (8 * i.val))) ∧
    (∀ i : Fin wire.size, stateAt n base (192 + i.val) = wire[i.val].toBitVec) ∧
    (∀ j < 2096, j < 184 ∨ 192 + wire.size ≤ j → stateAt n base j = stateAt m base j))

theorem EndResult.published {m n : Memory} {base rc : Address} {x : Input} {sk : Vector UInt8 32}
    (h : EndResult m n base rc x sk) (valid : x.Valid) : PublicationResult m n base rc x sk := by
  refine ⟨h.1,?_,?_⟩
  · intro bad
    rcases outcomes x sk with ⟨code,empty⟩ | ⟨wire,ok⟩
    · refine ⟨code,fun j hj => ?_⟩
      rw [h.2 j hj,empty];rfl
    · exact (bad (h.1.trans (by rw [ok];rfl))).elim
  · intro zero
    rcases outcomes x sk with ⟨code,_⟩ | ⟨wire,ok⟩
    · have eq := h.1.symm.trans zero
      simp only [List.mem_cons,List.not_mem_nil,or_false] at code
      rcases code with a | a | a | a <;> rw [a] at eq <;> contradiction
    have found : (reference x sk).2 = some wire := congrArg Prod.snd ok
    obtain ⟨_,size,len,d,sig,key,signed,width,enc⟩ := success x valid sk wire found
    change wire.size ≤ 300 at size
    refine ⟨wire,d,sig,ok,size,len,key,signed,width,enc,?_,?_,?_⟩
    · intro i
      rw [h.2 _ (by omega),found,record_length]
    · intro i
      rw [h.2 _ (by omega),found,record_byte]
    · intro j hj off
      rw [h.2 j hj,found,outside _ _ _ off]

end Discv5.RecordBuild
