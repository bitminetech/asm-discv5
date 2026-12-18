import ImportedProofs.Secp256k1ECDH.X86_64.Call
import Proofs.Discv5DeriveKeysBytes

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.X86_64 (byteView byteView_read)
open AES128GHASH.RV64 (octets)
open EthLibIdentity.Cryptography.Secp256k1 (ofBytesBE)
open Discv5.DeriveKeys (Input reference status encode material ecdhStatus secretAt)
open Secp256k1PublicKey (validScalar)

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure KeyInputs (s : Cpu) (i : Input) : Prop where
  publicKey : octets (byteView s.mem) (s.regs.get .rdi) 33 = i.publicKey.toList
  privateKey : octets (byteView s.mem) (s.regs.get .rsi) 32 = i.privateKey.toList

theorem KeyInputs.decode {s : Cpu} {i : Input} (keys : KeyInputs s i) :
    inputTag s = (i.publicKey.toList.headD 0).toNat ∧
    inputX s = ofBytesBE i.publicKey.toList.tail ∧
    (scalarWords s).value = i.scalar := by
  obtain ⟨tag, coord⟩ := Discv5.DeriveKeys.peer_octets keys.publicKey
  refine ⟨?_, ?_, Discv5.DeriveKeys.scalar_octets keys.privateKey⟩
  · rw [byteView_read] at tag; exact tag
  · unfold inputX
    rw [← Discv5.IDVerify.readBigEndian_words]
    exact coord

theorem KeyInputs.call {s : Cpu} {a : Authority} {i : Input} (keys : KeyInputs s i)
    (h : Resources s a) :
    ∃ t events, Call s t a events i := by
  obtain ⟨tag, coord, scalar⟩ := keys.decode
  exact h.call (by rw [peerPoint, tag, coord]; rfl) scalar

theorem KeyInputs.public {s t : Cpu} {i j : Input}
    (l : KeyInputs s i) (r : KeyInputs t j) (keyBytes : i.publicKey = j.publicKey)
    (reveal : i.lift.isSome = true → (validScalar i.scalar ↔ validScalar j.scalar))
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (src : s.regs.get .rdi = t.regs.get .rdi) (key : s.regs.get .rsi = t.regs.get .rsi)
    (dest : s.regs.get .rdx = t.regs.get .rdx) : PublicInputs s t := by
  obtain ⟨tagS, xS, dS⟩ := l.decode
  obtain ⟨tagT, xT, dT⟩ := r.decode
  refine ⟨pc, sp, src, key, dest, by rw [tagS, tagT, keyBytes], by rw [xS, xT, keyBytes], ?_⟩
  rw [peerPoint, tagS, xS, dS, dT]
  exact reveal

theorem Call.derive {s t : Cpu} {a : Authority} {events : List Event} {i : Input}
    (run : Call s t a events i) :
    status (reference i) = (if ecdhStatus i = 0 then 0 else 2) ∧
    (reference i).map encode = (if ecdhStatus i = 0 then
      some (material i (secretAt (byteView t.mem) (s.regs.get .rdx))) else none) := by
  have answer := run.result.shared
  rw [outputBytes, Discv5.DeriveKeys.compressed_octets] at answer
  exact Discv5.DeriveKeys.derived_octets answer

end Discv5.Imported.Secp256k1ECDH.X86_64
