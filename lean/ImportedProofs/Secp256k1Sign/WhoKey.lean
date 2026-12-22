import ImportedProofs.Secp256k1Sign.WhoRandom
import ImportedProofs.Secp256k1Sign.InitPublic
import ImportedProofs.Secp256k1Sign.InitKey

namespace Discv5.OnWhoareyou

open EthLibIdentity.Cryptography.Secp256k1 (Point Fn ofBytesBE)
open Discv5.Init (Config)

set_option maxHeartbeats 150000
set_option maxRecDepth 6000

attribute [local irreducible] Point.mul ephemeral

/-- Only the key field is read by the shared public-key call proofs. -/
def keyContext (i : Input) : Config :=
  ⟨ephemeral i,1,Vector.replicate 32 0,0,0,0,Vector.replicate 16 0,0,0,0,0,0⟩

private theorem bytes33 (b : ByteArray) (len : b.size = 33) :
    (Vector.ofFn (fun j : Fin 33 => b[j.val]!)).toList = b.data.toList := by
  apply List.ext_getElem
  · rw [Vector.length_toList,Array.length_toList]
    exact len.symm
  · intro n h g
    have lt : n < b.size := by simpa using g
    simp [getElem!_pos,lt]
    rfl

private theorem encode (c : Config) :
    publicKey c.key = c.scalar.map fun d =>
      Vector.ofFn (fun j : Fin 33 => (Point.mul d Point.generator).encodeCompressed[j.val]!) := by
  unfold Config.scalar publicKey
  dsimp only
  split <;> rfl

private theorem encoded_result (c : Config) :
    (publicKey c.key).map Vector.toList = c.keyResult.map (fun b => b.data.toList) := by
  rw [encode,Config.keyResult]
  cases ok : c.scalar with
  | none => rfl
  | some d => exact congrArg some (bytes33 _ (Init.sizes ok).1)

theorem key_result (i : Input) :
    (publicKey (ephemeral i)).map Vector.toList = (keyContext i).keyResult.map
      (fun b => b.data.toList) := encoded_result (keyContext i)

attribute [local irreducible] keyContext publicKey Config.scalar Config.keyResult

theorem key_valid (i : Input) :
    (keyContext i).scalar.isSome = (publicKey (ephemeral i)).isSome := by
  have h := congrArg Option.isSome (key_result i).symm
  simpa only [Config.keyResult,Option.isSome_map] using h

theorem ControlPublic.key_validity {i j : Input} {k : Nat}
    (pub : ControlPublic i j) (w : waiting i = some k) :
    (keyContext i).scalar.isSome = (keyContext j).scalar.isSome := by
  rw [key_valid,key_valid,pub.drawn k w]

def KeyResult (v : Option (Vector UInt8 33)) (status : BitVec 64) (data : List UInt8) :=
  match v with
  | none => status = 4
  | some key => status = 0 ∧ data = key.toList

def KeyOutcome (i : Input) := KeyResult (publicKey (ephemeral i))

private theorem transfer {v : Option (Vector UInt8 33)} {b : Option ByteArray}
    {status : BitVec 64} {data : List UInt8}
    (h : match b with
      | none => status = 4
      | some key => status = 0 ∧ data = key.data.toList)
    (eq : v.map Vector.toList = b.map (fun a => a.data.toList)) :
    KeyResult v status data := by
  cases v <;> cases b
  · exact h
  · cases eq
  · cases eq
  · exact ⟨h.1,h.2.trans (Option.some.inj eq).symm⟩

theorem key_outcome {i : Input} {status : BitVec 64} {data : List UInt8}
    (h : match (keyContext i).keyResult with
      | none => status = 4
      | some key => status = 0 ∧ data = key.data.toList) :
    KeyOutcome i status data := transfer (status := status) (data := data) h (key_result i)

theorem KeyResult.status {k : Option (Vector UInt8 33)} {rc : BitVec 64} {data : List UInt8}
    (h : KeyResult k rc data) : rc = 0#64 ↔ k.isSome = true := by
  cases k with
  | none =>
    change rc = 4 at h
    rw [h]
    decide
  | some k =>
    change rc = 0 ∧ _ at h
    rw [h.1]
    exact iff_of_true rfl rfl

end Discv5.OnWhoareyou
