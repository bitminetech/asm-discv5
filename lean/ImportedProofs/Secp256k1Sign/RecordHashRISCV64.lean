import ImportedProofs.Secp256k1Sign.RecordDigest
import ImportedProofs.Secp256k1Sign.HashRISCV64
import Equal.Discv5HashRISCV64

namespace Discv5.RecordBuild.RISCV64
open Discv5.IDSign (digest_octets)
open AES128GHASH.RV64 (octets)
set_option maxHeartbeats 1900000
set_option maxRecDepth 23000
attribute [local irreducible] content digest

open Crypto.RISCV64 (CPU)
open Discv5.Hash.RISCV64 (HashReturn hashReference hashMessage)
open Discv5.IDVerify.RISCV64 (hash_message_octets)

theorem digest_reference {s : CPU} {x : Input}
    (selected : s.reg 13 = 1) (size : (s.reg 11).toNat = (content x).length)
    (fits : (payload x).length ≤ 233)
    (buffer : Buffer s.mem (s.reg 10) (content x)) :
    hashReference s = (0,digest x) := by
  have raw := hash_message_octets s
  rw [size] at raw
  have loaded : hashMessage s = Hash.stackInput (pack (content x)) := by
    rw [← buffer.packed raw]
    rfl
  rw [hashReference,selected,if_neg (by decide : (1 : BitVec 64) ≠ 0)]
  exact content_digest fits loaded

theorem digest_run {s out : CPU} {x : Input}
    (run : HashReturn s out (hashReference s))
    (selected : s.reg 13 = 1) (size : (s.reg 11).toNat = (content x).length)
    (fits : (payload x).length ≤ 233)
    (buffer : Buffer s.mem (s.reg 10) (content x)) :
    out.reg 10 = 0 ∧ octets out.mem (s.reg 12) 32 = (digest x).toList := by
  rw [digest_reference selected size fits buffer] at run
  exact ⟨run.status,digest_octets run.digest⟩

open Discv5.Hash.RISCV64 (NativeEntry SerialRun NativeDigest)
open Discv5.Reseed.RISCV64 (TranslatedMemory physicalDigest)

theorem digest_native {layout : TranslatedMemory} {p linked s m out events} {x : Input}
    (entry : NativeEntry layout layout.owned p linked s m)
    (ran : SerialRun layout linked s m events out)
    (selected : s.reg 13 = 1) (size : (s.reg 11).toNat = (content x).length)
    (fits : (payload x).length ≤ 233)
    (buffer : Buffer s.mem (s.reg 10) (content x)) :
    physicalDigest layout (s.reg 12) out = (digest x).map UInt8.toBitVec := by
  have result := _root_.RISCV64.discv5_hash.equal.reference.2 _ _ _ _ _ _ _ entry ran
  unfold NativeDigest at result
  rw [digest_reference selected size fits buffer] at result
  exact result

end Discv5.RecordBuild.RISCV64
