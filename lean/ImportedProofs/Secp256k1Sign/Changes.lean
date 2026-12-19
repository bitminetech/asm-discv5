import ImportedProofs.Secp256k1Sign.Record
import Reference.Discv5SetEndpoint
import Reference.Discv5OwnedKey

namespace Discv5.RecordBuild
open EthLibIdentity.Cryptography.Secp256k1
open EntrySet (Entry)

def initial (d : Fn) (seq : UInt64) (endpoint : List Entry) : Input :=
  let key := (Point.mul d Point.generator).encodeCompressed
  let id : Entry := ⟨"id".toUTF8.data.toList, "v4".toUTF8.data.toList⟩
  let secp : Entry := ⟨"secp256k1".toUTF8.data.toList, key.data.toList⟩
  ⟨seq,(SetEndpoint.update [id,secp] endpoint).2⟩

/-- The local record operation can publish only a complete, signed ENR
    within the protocol limit. A signing error stays distinguishable. -/
def build (x : Input) (d : Fn) : Except Secp256k1Error (Option ByteArray) := do
  if (payload x).length > 233 then return none
  let signature ← signRecord x d
  let wire := pack (signed x (unpack signature))
  return if wire.size ≤ EthLib.Networking.Enr.MAX_RECORD_SIZE then some wire else none

theorem built (x : Input) (ok : x.Valid) (d : Fn) (wire : ByteArray)
    (result : build x d = .ok (some wire)) :
    ∃ sig, signRecord x d = .ok sig ∧ sig.size = 64 ∧
      (x.record sig).encode = .ok wire ∧ wire.size ≤ 300 ∧ (payload x).length ≤ 231 := by
  unfold build at result
  split at result
  · cases result
  cases success : signRecord x d with
  | error err => rw [success] at result; cases result
  | ok sig =>
    rw [success] at result
    simp only [bind,Except.bind,pure,Except.pure] at result
    split at result
    · rename_i bound
      obtain ⟨_,_,size,encoded,fits⟩ := signed_record x ok d sig success
      cases result
      exact ⟨sig,rfl,size,encoded,bound,fits.mp bound⟩
    · cases result

def change (x : Input) (d : Fn) (writes : List Entry) :
    Except Secp256k1Error (Input × Option ByteArray) := do
  let (full,entries) := SetEndpoint.update x.entries writes
  if full then return (x,none)
  let next : Input := ⟨x.seq + 1,entries⟩
  match ← build next d with
  | none => return (x,none)
  | some wire => return (next,some wire)

theorem no_publication (x : Input) (d : Fn) (writes : List Entry) (after : Input)
    (result : change x d writes = .ok (after,none)) : after = x := by
  unfold change at result
  cases table : SetEndpoint.update x.entries writes with
  | mk full entries =>
    rw [table] at result
    cases full with
    | true => cases result; rfl
    | false =>
      simp only [Bool.false_eq_true,if_false] at result
      cases h : build ⟨x.seq + 1,entries⟩ d with
      | error e => rw [h] at result; cases result
      | ok out =>
        rw [h] at result
        cases out with
        | none => cases result; rfl
        | some => cases result

end Discv5.RecordBuild
