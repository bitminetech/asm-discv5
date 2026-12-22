import ImportedProofs.Secp256k1Sign.DatagramControl
import ImportedProofs.Secp256k1Sign.DatagramCallARM64

namespace Discv5.OnDatagram.ARM64

open Arm64
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.Poly1305.ARM64 (decodeAt)

set_option maxRecDepth 68000
set_option maxHeartbeats 42000000

def offset : Block → Nat
  | .entry => 0
  | .family => 52
  | .clear => 64
  | .packet => 72
  | .decode => 120
  | .status => 140
  | .message => 144
  | .afterMessage => 192
  | .challenge => 196
  | .afterChallenge => 208
  | .exit => 216
  | .call e => site e

def block (l : LinkLayout) : Block → List Instr
  | .entry => ((instructions l).drop 0).take 12
  | .family => ((instructions l).drop 13).take 3
  | .clear => ((instructions l).drop 16).take 2
  | .packet => ((instructions l).drop 18).take 11
  | .decode => ((instructions l).drop 30).take 4
  | .status => ((instructions l).drop 35).take 1
  | .message => ((instructions l).drop 36).take 11
  | .afterMessage => ((instructions l).drop 48).take 1
  | .challenge => ((instructions l).drop 49).take 2
  | .afterChallenge => ((instructions l).drop 52).take 1
  | .exit => ((instructions l).drop 54).take 7
  | .call e => [branch l e]

def localSteps (l : LinkLayout) (r : Route) :=
  ((path r).flatMap (block l)).length

theorem path_bound (l : LinkLayout) (r : Route) :
    localSteps l r ≤ 61 := by
  rcases r with ⟨v, _ | h⟩
  · cases l <;> cases v <;> decide +kernel
  · cases l <;> cases v <;> cases h <;> decide +kernel

def atOffsets : Nat → List Instr → List (Nat × Instr)
  | _, [] => []
  | off, i :: rest => (off,i) :: atOffsets (off + 4) rest

def located (l : LinkLayout) (b : Block) := atOffsets (offset b) (block l b)

theorem layout_exact (l : LinkLayout) :
    (order.flatMap (located l)).map Prod.fst = (List.range 61).map (4 * ·) := by
  cases l <;> decide +kernel

theorem block_decoded (l : LinkLayout) (b : Block) :
    ∀ pair ∈ located l b, decodeAt (image l) pair.1 = some pair.2 := by
  have all : (order.flatMap (located l)).all
      (fun p => decide (decodeAt (image l) p.1 = some p.2)) = true := by
    cases l <;> decide +kernel
  intro pair member
  exact of_decide_eq_true (List.all_eq_true.mp all pair (List.mem_flatMap.mpr ⟨b,all_blocks b,member⟩))

end Discv5.OnDatagram.ARM64
