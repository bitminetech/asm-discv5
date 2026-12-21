import ImportedProofs.Secp256k1Sign.InitControl
import ImportedProofs.Secp256k1Sign.InitCallRISCV64

namespace Discv5.Init.RISCV64

open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 68000
set_option maxHeartbeats 42000000

def offset : Block → Nat
  | .args .stage => 0
  | .args .publicKey => 54
  | .args .secret => 72
  | .args .decompress => 84
  | .args .hash => 90
  | .args .reseed => 106
  | .args .identity => 198
  | .args .publicEntry => 240
  | .args .endpoint => 264
  | .args .build => 274
  | .args .publish => 282
  | .args .clear => 296
  | .checkKey => 64
  | .rejectKey => 72
  | .checkBuild => 280
  | .ok => 308
  | .exit => 310
  | .call c => site c

def limits (l : LinkLayout) (cap4 cap6 : Bool) : List Site :=
  ((sites l).drop 40).take 12 ++
    (if cap4 then ((sites l).drop 52).take 1 else []) ++
    ((sites l).drop 53).take 4 ++
    (if cap6 then ((sites l).drop 57).take 1 else []) ++
    ((sites l).drop 58).take 6

def block (l : LinkLayout) (cap4 cap6 : Bool) : Block → List Site
  | .args .stage => ((sites l).drop 0).take 22
  | .args .publicKey => ((sites l).drop 23).take 2
  | .args .secret => ((sites l).drop 29).take 3
  | .args .decompress => ((sites l).drop 33).take 1
  | .args .hash => ((sites l).drop 35).take 4
  | .args .reseed => limits l cap4 cap6
  | .args .identity => ((sites l).drop 65).take 11
  | .args .publicEntry => ((sites l).drop 77).take 6
  | .args .endpoint => ((sites l).drop 84).take 2
  | .args .build => ((sites l).drop 87).take 1
  | .args .publish => ((sites l).drop 90).take 4
  | .args .clear => ((sites l).drop 95).take 2
  | .checkKey => ((sites l).drop 26).take 3
  | .rejectKey => []
  | .checkBuild => ((sites l).drop 89).take 1
  | .ok => ((sites l).drop 98).take 1
  | .exit => ((sites l).drop 99).take 17
  | .call e => [callSite l e]

def localSteps (l : LinkLayout) (cap4 cap6 : Bool) (r : Route) :=
  ((path r).flatMap (block l cap4 cap6)).length

theorem path_bound (l : LinkLayout) (a b : Bool) (r : Route) :
    localSteps l a b r ≤ 116 := by
  cases l <;> cases a <;> cases b <;> cases r <;> decide +kernel

theorem layout_exact (l : LinkLayout) :
    order.flatMap (block l true true) = sites l := by cases l <;> rfl

theorem block_member (l : LinkLayout) (a b : Bool) (u : Block) {i : Site}
    (seen : i ∈ block l a b u) : i ∈ sites l := by
  have portion (k n : Nat) (h : i ∈ ((sites l).drop k).take n) : i ∈ sites l :=
    List.mem_of_mem_drop (List.mem_of_mem_take h)
  cases u with
  | call e =>
    change i ∈ [callSite l e] at seen
    rw [List.mem_singleton] at seen
    exact seen.symm ▸ member l e
  | args e =>
    cases e <;> first | exact portion _ _ seen | skip
    simp only [block,limits,List.mem_append] at seen
    rcases seen with (((h | h) | h) | h) | h
    · exact portion _ _ h
    · split at h
      · exact portion _ _ h
      · exact (List.not_mem_nil h).elim
    · exact portion _ _ h
    · split at h
      · exact portion _ _ h
      · exact (List.not_mem_nil h).elim
    · exact portion _ _ h
  | rejectKey => exact (List.not_mem_nil seen).elim
  | _ => exact portion _ _ seen

end Discv5.Init.RISCV64
