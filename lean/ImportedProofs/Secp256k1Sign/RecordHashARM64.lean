import ImportedProofs.Secp256k1Sign.RecordDigest
import ImportedProofs.Secp256k1Sign.HashARM64
import Equal.Discv5HashARM64

namespace Discv5.RecordBuild.ARM64
open Discv5.IDSign (digest_octets)
open AES128GHASH.RV64 (octets)
set_option maxHeartbeats 1900000
set_option maxRecDepth 23000
attribute [local irreducible] content digest

open Arm64
open Discv5.Hash.ARM64
open Discv5.IDVerify.ARM64 (rawInput_octets)

theorem digest_run {base copy sha keccak calls} {s out : State} {seen : CallTrace} {x : Input}
    (admitted : Entry base copy sha keccak calls s)
    (run : Completed base copy sha keccak calls s out seen)
    (selected : selector s = 1#64) (size : (s.readReg64 .x1).toNat = (content x).length)
    (fits : (payload x).length ≤ 233)
    (buffer : Buffer s.mem (s.readReg64 .x0) (content x)) :
    out.readReg64 .x0 = 0 ∧ octets out.mem (digestAddress s) 32 = (digest x).toList := by
  have loaded : input s = pack (content x) := by
    unfold input
    rw [size]
    exact buffer.packed (rawInput_octets _ _ _)
  have h := _root_.ARM64.discv5_hash.equal.reference _ _ _ _ _ _ _ _ admitted run
  unfold resultDigest at h
  rw [selected,loaded,(hash_ready x fits).2.2] at h
  exact ⟨h.1,digest_octets h.2⟩

end Discv5.RecordBuild.ARM64
