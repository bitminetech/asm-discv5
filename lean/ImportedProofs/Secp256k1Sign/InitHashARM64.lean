import ImportedProofs.Secp256k1Sign.InitHash
import ImportedProofs.Secp256k1Sign.InitExpandARM64
import ImportedProofs.Secp256k1Sign.HashARM64
import Equal.Discv5HashARM64

namespace Discv5.Init.ARM64
open Discv5.IDSign (digest_octets)
open AES128GHASH.RV64 (octets)
set_option maxHeartbeats 1900000
set_option maxRecDepth 23000
open EthLibIdentity.Cryptography.Secp256k1 (Fn Point)
attribute [local irreducible] Point.mul nodeId

open Arm64
open Discv5.Hash.ARM64
open Discv5.IDVerify.ARM64 (rawInput_octets)

theorem Expand.Return.expanded {s t : State} {d : Fn} {p tr}
    (h : Expand.Return s t d p tr) : Expanded t.mem (s.readReg64 .x1) d :=
  Init.expanded h.bytes

theorem digest_run {base copy sha keccak calls} {s out : State} {seen : CallTrace} {c : Config} {d : Fn}
    (admitted : Entry base copy sha keccak calls s)
    (run : Completed base copy sha keccak calls s out seen)
    (selected : selector s = 1#64) (size : (s.readReg64 .x1).toNat = 64)
    (ok : c.scalar = some d)
    (buffer : Expanded s.mem (s.readReg64 .x0) d) :
    out.readReg64 .x0 = 0 ∧ octets out.mem (digestAddress s) 32 = (nodeId d).toList := by
  have loaded : input s = coordinates (Point.mul d Point.generator) := by
    unfold input
    rw [size]
    exact buffer.input (rawInput_octets _ _ _)
  have h := _root_.ARM64.discv5_hash.equal.reference _ _ _ _ _ _ _ _ admitted run
  unfold resultDigest at h
  have answer : Hash.reference 1#64 (coordinates (Point.mul d Point.generator)) = (0,nodeId d) := by
    unfold nodeId
    exact (identity ok).2
  rw [selected,loaded,answer] at h
  exact ⟨h.1,digest_octets h.2⟩

end Discv5.Init.ARM64
