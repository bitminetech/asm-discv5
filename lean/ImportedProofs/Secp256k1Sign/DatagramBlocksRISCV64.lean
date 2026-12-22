import ImportedProofs.Secp256k1Sign.DatagramControl
import ImportedProofs.Secp256k1Sign.DatagramCallRISCV64

namespace Discv5.OnDatagram.RISCV64

open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 68000
set_option maxHeartbeats 42000000

def offset : Block → Nat
  | .entry => 0
  | .family => 48
  | .clear => 58
  | .packet => 66
  | .decode => 112
  | .status => 130
  | .message => 132
  | .afterMessage => 174
  | .challenge => 176
  | .afterChallenge => 186
  | .exit => 192
  | .call e => site e

def block (l : LinkLayout) : Block → List Site
  | .entry => ((sites l).drop 0).take 19
  | .family => ((sites l).drop 20).take 3
  | .clear => ((sites l).drop 23).take 2
  | .packet => ((sites l).drop 25).take 12
  | .decode => ((sites l).drop 38).take 4
  | .status => ((sites l).drop 43).take 1
  | .message => ((sites l).drop 44).take 11
  | .afterMessage => ((sites l).drop 56).take 1
  | .challenge => ((sites l).drop 57).take 2
  | .afterChallenge => ((sites l).drop 60).take 1
  | .exit => ((sites l).drop 62).take 15
  | .call e => [callSite l e]

def localSteps (l : LinkLayout) (r : Route) :=
  ((path r).flatMap (block l)).length

theorem path_bound (l : LinkLayout) (r : Route) :
    localSteps l r ≤ 77 := by
  rcases r with ⟨v, _ | h⟩
  · cases l <;> cases v <;> decide +kernel
  · cases l <;> cases v <;> cases h <;> decide +kernel

theorem layout_exact (l : LinkLayout) : order.flatMap (block l) = sites l := by
  cases l <;> rfl

theorem block_inside (l : LinkLayout) (b : Block) {p : Site} (seen : p ∈ block l b) :
    p ∈ sites l := by
  rw [← layout_exact]
  exact List.mem_flatMap.mpr ⟨b,all_blocks b,seen⟩

end Discv5.OnDatagram.RISCV64
