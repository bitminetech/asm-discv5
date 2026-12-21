import ImportedProofs.Secp256k1Sign.InitHash
import ImportedProofs.Secp256k1Sign.InitExpandRISCV64
import ImportedProofs.Secp256k1Sign.HashRISCV64
import Equal.Discv5HashRISCV64

namespace Discv5.Init.RISCV64
open Discv5.IDSign (digest_octets)
open AES128GHASH.RV64 (octets)
set_option maxHeartbeats 1900000
set_option maxRecDepth 23000
open EthLibIdentity.Cryptography.Secp256k1 (Fn Point)
attribute [local irreducible] Point.mul nodeId

open Crypto.RISCV64 (CPU)
open Discv5.Hash.RISCV64 (HashReturn hashReference hashMessage)
open Discv5.IDVerify.RISCV64 (hash_message_octets)

theorem Expand.Post.expanded {s t : CPU} {d : Fn}
    (h : Expand.Post s t d) : Expanded t.mem (s.reg 11) d :=
  Init.expanded h.bytes

theorem digest_reference {s : CPU} {c : Config} {d : Fn}
    (selected : s.reg 13 = 1) (size : (s.reg 11).toNat = 64)
    (ok : c.scalar = some d)
    (buffer : Expanded s.mem (s.reg 10) d) :
    hashReference s = (0,nodeId d) := by
  have raw := hash_message_octets s
  rw [size] at raw
  rw [hashReference,selected,if_neg (by decide : (1 : BitVec 64) ≠ 0)]
  exact buffer.digest ok raw rfl

theorem digest_run {s out : CPU} {c : Config} {d : Fn}
    (run : HashReturn s out (hashReference s))
    (selected : s.reg 13 = 1) (size : (s.reg 11).toNat = 64)
    (ok : c.scalar = some d)
    (buffer : Expanded s.mem (s.reg 10) d) :
    out.reg 10 = 0 ∧ octets out.mem (s.reg 12) 32 = (nodeId d).toList := by
  rw [digest_reference selected size ok buffer] at run
  exact ⟨run.status,digest_octets run.digest⟩

open Discv5.Hash.RISCV64 (NativeEntry SerialRun NativeDigest)
open Discv5.Reseed.RISCV64 (TranslatedMemory physicalDigest)

theorem digest_native {layout : TranslatedMemory} {p linked s m out events} {c : Config} {d : Fn}
    (entry : NativeEntry layout layout.owned p linked s m)
    (ran : SerialRun layout linked s m events out)
    (selected : s.reg 13 = 1) (size : (s.reg 11).toNat = 64)
    (ok : c.scalar = some d)
    (buffer : Expanded s.mem (s.reg 10) d) :
    physicalDigest layout (s.reg 12) out = (nodeId d).map UInt8.toBitVec := by
  have result := _root_.RISCV64.discv5_hash.equal.reference.2 _ _ _ _ _ _ _ entry ran
  unfold NativeDigest at result
  rw [digest_reference selected size ok buffer] at result
  exact result

end Discv5.Init.RISCV64
