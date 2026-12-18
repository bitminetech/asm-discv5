import ImportedProofs.Secp256k1ECDH.ARM64.Call
import Proofs.Discv5DeriveKeysBytes

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (Word)
open Crypto.ARM64.Imported (InstructionObservation)
open AES128GHASH.RV64 (octets)
open EthLibIdentity.Cryptography.Secp256k1 (ofBytesBE)
open Discv5.DeriveKeys (Input reference status encode material ecdhStatus secretAt)
open Secp256k1PublicKey (validScalar)

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure KeyInputs (s : State) (i : Input) : Prop where
  publicKey : octets s.mem (s.readReg64 .x0) 33 = i.publicKey.toList
  privateKey : octets s.mem (s.readReg64 .x1) 32 = i.privateKey.toList

theorem KeyInputs.decode {s : State} {i : Input} (keys : KeyInputs s i) :
    inputTag s = (i.publicKey.toList.headD 0).toNat ∧
    inputX s = ofBytesBE i.publicKey.toList.tail ∧
    (scalarWords s).value = i.scalar := by
  obtain ⟨tag, coord⟩ := Discv5.DeriveKeys.peer_octets keys.publicKey
  refine ⟨?_, ?_, Discv5.DeriveKeys.scalar_octets keys.privateKey⟩
  · exact tag
  · exact coord

theorem KeyInputs.call {s : State} {i : Input} (keys : KeyInputs s i)
    (h : Resources s) (away : ¬ (linked s).Contains (s.readReg64 .lr)) :
    ∃ t events, Call s t events i := by
  obtain ⟨tag, coord, scalar⟩ := keys.decode
  exact h.call (by rw [peerPoint, tag, coord]; rfl) scalar away

theorem KeyInputs.public {s t : State} {i j : Input}
    (l : KeyInputs s i) (r : KeyInputs t j) (keyBytes : i.publicKey = j.publicKey)
    (reveal : i.lift.isSome = true → (validScalar i.scalar ↔ validScalar j.scalar))
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (src : s.readReg64 .x0 = t.readReg64 .x0) (key : s.readReg64 .x1 = t.readReg64 .x1)
    (dest : s.readReg64 .x2 = t.readReg64 .x2) : PublicInputs s t := by
  obtain ⟨tagS, xS, dS⟩ := l.decode
  obtain ⟨tagT, xT, dT⟩ := r.decode
  refine ⟨pc, sp, src, key, dest, by rw [tagS, tagT, keyBytes], by rw [xS, xT, keyBytes], ?_⟩
  rw [peerPoint, tagS, xS, dS, dT]
  exact reveal

theorem Call.derive {s t : State} {events : List InstructionObservation} {i : Input}
    (run : Call s t events i) :
    status (reference i) = (if ecdhStatus i = 0 then 0 else 2) ∧
    (reference i).map encode = (if ecdhStatus i = 0 then
      some (material i (secretAt t.mem (s.readReg64 .x2))) else none) := by
  have answer := run.result.shared
  rw [outputBytes, Discv5.DeriveKeys.compressed_octets] at answer
  exact Discv5.DeriveKeys.derived_octets answer

end Discv5.Imported.Secp256k1ECDH.ARM64
