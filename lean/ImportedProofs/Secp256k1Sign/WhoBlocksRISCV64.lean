import ImportedProofs.Secp256k1Sign.WhoControl
import ImportedProofs.Secp256k1Sign.WhoCallRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 68000
set_option maxHeartbeats 42000000

def offset : Block → Nat
  | .args .findRequest => 0
  | .test .found => 38
  | .test .pending => 42
  | .args .drawKey => 54
  | .args .publicKey => 82
  | .test .key => 106
  | .args .copyLocal => 110
  | .args .copyRemote => 132
  | .args .derive => 142
  | .test .derived => 182
  | .args .sign => 186
  | .test .signed => 214
  | .args .copyPoint => 218
  | .args .install => 240
  | .args .drawIV => 272
  | .args .copyId => 296
  | .args .storeCounter => 312
  | .args .drawTail => 324
  | .test .attach => 336
  | .args .copyRecord => 370
  | .args .message => 390
  | .args .encode => 398
  | .test .encoded => 458
  | .args .send => 460
  | .args .copyNonce => 470
  | .args .resend => 484
  | .exit => 510
  | .call e => callOffset e

def block (l : LinkLayout) : Block → List Site
  | .args .findRequest => ((sites l).drop 0).take 16
  | .test .found => ((sites l).drop 17).take 1
  | .test .pending => ((sites l).drop 18).take 4
  | .args .drawKey => ((sites l).drop 22).take 7
  | .args .publicKey => ((sites l).drop 30).take 6
  | .test .key => ((sites l).drop 37).take 1
  | .args .copyLocal => ((sites l).drop 38).take 5
  | .args .copyRemote => ((sites l).drop 44).take 2
  | .args .derive => ((sites l).drop 47).take 11
  | .test .derived => ((sites l).drop 59).take 1
  | .args .sign => ((sites l).drop 60).take 8
  | .test .signed => ((sites l).drop 69).take 1
  | .args .copyPoint => ((sites l).drop 70).take 5
  | .args .install => ((sites l).drop 76).take 9
  | .args .drawIV => ((sites l).drop 86).take 8
  | .args .copyId => ((sites l).drop 95).take 3
  | .args .storeCounter => ((sites l).drop 99).take 3
  | .args .drawTail => ((sites l).drop 103).take 3
  | .test .attach => ((sites l).drop 107).take 9
  | .args .copyRecord => ((sites l).drop 116).take 4
  | .args .message => ((sites l).drop 121).take 2
  | .args .encode => ((sites l).drop 124).take 17
  | .test .encoded => ((sites l).drop 142).take 1
  | .args .send => ((sites l).drop 143).take 2
  | .args .copyNonce => ((sites l).drop 146).take 3
  | .args .resend => ((sites l).drop 150).take 7
  | .exit => ((sites l).drop 158).take 15
  | .call e => [callSite l e]

def localSteps (l : LinkLayout) (r : Route) :=
  ((path r).flatMap (block l)).length

theorem path_bound (l : LinkLayout) (r : Route) :
    localSteps l r ≤ 173 := by
  have bound := (path_inside r).flatMap (block l)
  apply Nat.le_trans bound.length_le
  cases l <;> decide +kernel

theorem layout_exact (l : LinkLayout) : order.flatMap (block l) = sites l := by
  cases l <;> rfl

theorem block_inside (l : LinkLayout) (b : Block) {p : Site} (seen : p ∈ block l b) :
    p ∈ sites l := by
  rw [← layout_exact]
  exact List.mem_flatMap.mpr ⟨b,all_blocks b,seen⟩

end Discv5.OnWhoareyou.RISCV64
