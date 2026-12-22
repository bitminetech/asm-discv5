import ImportedProofs.Secp256k1Sign.WhoKey
import ImportedProofs.Secp256k1Sign.WhoDrawARM64
import ImportedProofs.Secp256k1Sign.InitPublicReturnARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Init.ARM64.KeyCall
open Discv5.Imported.Secp256k1PublicKey.ARM64 (compressedAt)

set_option maxRecDepth 20000
set_option maxHeartbeats 900000
attribute [local irreducible] keyContext publicKey ephemeral

variable {i j : Input} {idx : Nat} {p : BitVec 64}
variable {s t u : State}

theorem key_pair (h : Entry p s (keyContext i)) (k : Entry p t (keyContext j))
    (cpu : Together s t) (pub : ControlPublic i j) (w : waiting i = some idx) :
    ∃ tr u v, Return p s u (keyContext i) tr ∧ Return p t v (keyContext j) tr ∧
      tr.length ≤ budget := pair_validity h k (pub.key_validity w) cpu

theorem key_return {tr} (l : LinkLayout) (base : BitVec 64)
    (link : s.readReg64 .lr = base + 108)
    (r : Return p s u (keyContext i) tr) :
    KeyOutcome i (u.readReg64 .x0) (compressedAt u.mem (s.readReg64 .x1)) ∧
    runDecoded (block l (.test .key)) u =
      u.setPC (base + if (publicKey (ephemeral i)).isSome then 112 else 556) := by
  have ok := key_outcome (i := i) (status := u.readReg64 .x0)
    (data := compressedAt u.mem (s.readReg64 .x1)) r.result
  refine ⟨ok,?_⟩
  rw [key_check l u base (r.pc.trans link),if_congr (KeyResult.status ok) rfl rfl]

end Discv5.OnWhoareyou.ARM64
