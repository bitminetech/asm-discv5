import ImportedProofs.Secp256k1Sign.WhoKey
import ImportedProofs.Secp256k1Sign.WhoDrawRISCV64
import ImportedProofs.Secp256k1Sign.InitPublicKeyRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Baseline (BorrowScope)
open Discv5.Imported.Secp256k1PublicKey.RISCV64 (CallIn Environment PublicEntry)
open Discv5.Imported.Secp256k1PublicKey.ARM64 (compressedAt)

set_option maxRecDepth 20000
set_option maxHeartbeats 900000
attribute [local irreducible] keyContext publicKey ephemeral

variable {i j : Input} {idx : Nat} {p : BitVec 64}
variable {left right : CPU → BorrowScope} {s : CallIn p left} {t : CallIn p right}

theorem key_pair (h : Discv5.Init.RISCV64.KeyCall.Input s (keyContext i)) (k : Discv5.Init.RISCV64.KeyCall.Input t (keyContext j))
    (cpu : PublicEntry s.cpu t.cpu) (pub : ControlPublic i j) (w : waiting i = some idx)
    (envS : Environment s) (envT : Environment t) :
    ∃ tr u v, Discv5.Init.RISCV64.KeyCall.Return s envS (keyContext i) u tr ∧ Discv5.Init.RISCV64.KeyCall.Return t envT (keyContext j) v tr :=
  Discv5.Init.RISCV64.KeyCall.pair_validity h k (pub.key_validity w) cpu envS envT

theorem key_return {env u tr} (base : BitVec 64) (link : s.cpu.reg 1 = base + 106)
    (r : Discv5.Init.RISCV64.KeyCall.Return s env (keyContext i) u tr) :
    KeyOutcome i (u.1.reg 10) (compressedAt u.1.mem (s.cpu.reg 11)) ∧
    keyTest.step u.1 =
      {u.1 with pc := base + if (publicKey (ephemeral i)).isSome then 110 else 510} := by
  have ok := key_outcome (i := i) (status := u.1.reg 10)
    (data := compressedAt u.1.mem (s.cpu.reg 11)) r.result
  refine ⟨ok,?_⟩
  have status : u.1.reg 10#5 = 0#64 ↔ (publicKey (ephemeral i)).isSome = true := KeyResult.status ok
  rw [key_check u.1 base (r.ran.returned.trans link),if_congr status rfl rfl]

end Discv5.OnWhoareyou.RISCV64
