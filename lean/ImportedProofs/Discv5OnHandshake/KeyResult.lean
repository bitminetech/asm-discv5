import ImportedProofs.Discv5OnHandshake.Parties
import ImportedProofs.Discv5OnHandshake.Keys

namespace Discv5.OnHandshake

open Arm64 (Memory)
open Crypto.Baseline (Region)
open SendMessage (Layout)
open OnMessagePacket (Retained saves saves_inside)
open PacketEncode (SameBytes)
open AES128GHASH.RV64 (octets)
open DeriveKeys (Buffers)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

variable {l : Layout} {d : SendMessage.Input} {j : Nat} {i : Input}
  {m n : Memory} {code : Word} {keys : SessionKeys}

theorem read_input {b : Buffers} {stack : Region} (v : b.Valid stack)
    (same : ∀ p, b.shared p → n.read8 p = m.read8 p) :
    b.input n = b.input m := by
  have first := kept_octets (m := m) (n := n) v.scalar (fun p h => same p (.inl h))
  have second := kept_octets (m := m) (n := n) v.peer (fun p h => same p (.inr (.inl h)))
  have salt := kept_octets (m := m) (n := n) v.challenge (fun p h => same p (.inr (.inr (.inl h))))
  have ids := kept_octets (m := m) (n := n) v.parties (fun p h => same p (.inr (.inr (.inr h))))
  change octets n b.ids 64 = octets m b.ids 64 at ids
  have left := congrArg (List.take 32) ids
  have right := congrArg (List.drop 32) ids
  rw [IDVerify.octets_take _ _ _ _ (by decide),IDVerify.octets_take _ _ _ _ (by decide)] at left
  rw [IDVerify.octets_drop,IDVerify.octets_drop] at right
  change octets n b.scalar 32 = octets m b.scalar 32 at first
  change octets n b.peer 33 = octets m b.peer 33 at second
  change octets n b.challenge 63 = octets m b.challenge 63 at salt
  change octets n (b.ids+32#64) 32 = octets m (b.ids+32#64) 32 at right
  simp only [Buffers.input,DeriveKeys.vectorAt,first,second,salt,left,right]

def materialArea (l : Layout) : Region := ⟨l.scratch.base+13064,32⟩

structure KeyResult (l : Layout) (i : Input) (j : Nat) (m n : Memory) (code : Word) : Prop where
  status : code = BitVec.ofNat 64 (DeriveKeys.status (DeriveKeys.reference (derivation i j)))
  success : ∀ ks, DeriveKeys.reference (derivation i j) = some ks →
    octets n (materialArea l).base 32 = (DeriveKeys.encode ks).data.toList
  failure : DeriveKeys.reference (derivation i j) = none →
    ∀ p, (materialArea l).Contains p → n.read8 p = m.read8 p
  rest : Retain l (materialArea l) m n
  frame : SameBytes m n (saves l)

theorem key_result (v : l.Valid d) (bound : j < 32)
    (status : code = BitVec.ofNat 64 (DeriveKeys.status (DeriveKeys.reference (derivation i j))))
    (success : ∀ data, (DeriveKeys.reference (derivation i j)).map DeriveKeys.encode = some data →
      octets n (materialArea l).base 32 = data.data.toList)
    (failure : DeriveKeys.reference (derivation i j) = none →
      ∀ p, (materialArea l).Contains p → n.read8 p = m.read8 p)
    (rest : ∀ p, Retained l p → ¬(materialArea l).Contains p → n.read8 p = m.read8 p) :
    KeyResult l i j m n code := by
  refine ⟨status,fun ks ok => success _ (by rw [ok]; rfl),failure,
    fun p h => rest p (.inl h),(saves_inside v).1,?_⟩
  intro p saved
  exact rest p (.inr saved) (fun h =>
    v.stackScratch p ⟨(saves_inside v).2 p saved,(key_loan v bound).output.2 p h⟩)

theorem KeyResult.code_ok (h : KeyResult l i j m n code) :
    code = 0 ↔ (DeriveKeys.reference (derivation i j)).isSome := by
  rw [h.status]
  cases DeriveKeys.reference (derivation i j) <;> simp [DeriveKeys.status]

theorem KeyResult.code_bad (h : KeyResult l i j m n code)
    (bad : DeriveKeys.reference (derivation i j) = none) :
    code = 2 ∧ OnMessagePacket.Intact l m n := by
  refine ⟨by rw [h.status,bad]; rfl,fun p hit => ?_⟩
  by_cases inside : (materialArea l).Contains p
  · exact h.failure bad p inside
  · exact h.rest p hit inside

end Discv5.OnHandshake
