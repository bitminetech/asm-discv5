import ImportedProofs.Secp256k1Sign.InitControl
import ImportedProofs.Secp256k1Sign.InitCallARM64

namespace Discv5.Init.ARM64

open Arm64
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.Poly1305.ARM64 (decodeAt)

set_option maxRecDepth 68000
set_option maxHeartbeats 42000000

def offset : Block → Nat
  | .args .stage => 0
  | .args .publicKey => 56
  | .args .secret => 80
  | .args .decompress => 96
  | .args .hash => 104
  | .args .reseed => 124
  | .args .identity => 208
  | .args .publicEntry => 248
  | .args .endpoint => 272
  | .args .build => 284
  | .args .publish => 296
  | .args .clear => 312
  | .checkKey => 68
  | .rejectKey => 80
  | .checkBuild => 292
  | .ok => 324
  | .exit => 328
  | .call c => site c

def buildArgs : List Instr := [mov .x0 .x20]
def keyTest : List Instr := keyResult ++ [.cbz .W64 true .x9 252]
def rejection : List Instr := []
def status : List Instr := [.cbz .W64 true .x0 36]
def ok : List Instr := [.moveWide .W64 .MOVZ .x0 0 0]

def block (l : LinkLayout) : Block → List Instr
  | .args .stage => prepare
  | .args .publicKey => keyArgs
  | .args .secret => copyArgs
  | .args .decompress => decompressArgs
  | .args .hash => hashArgs
  | .args .reseed => limits
  | .args .identity => timers ++ identityArgs
  | .args .publicEntry => publicArgs
  | .args .endpoint => endpointArgs
  | .args .build => buildArgs
  | .args .publish => publishArgs
  | .args .clear => clearArgs
  | .checkKey => keyTest
  | .rejectKey => rejection
  | .checkBuild => status
  | .ok => ok
  | .exit => leave
  | .call c => [branch l c]

def localSteps (l : LinkLayout) (r : Route) :=
  ((path r).flatMap (block l)).length

theorem path_bound (l : LinkLayout) (r : Route) :
    localSteps l r ≤ 90 := by
  cases l <;> cases r <;> decide +kernel

def atOffsets : Nat → List Instr → List (Nat × Instr)
  | _, [] => []
  | off, i :: rest => (off,i) :: atOffsets (off + 4) rest

def located (l : LinkLayout) (b : Block) := atOffsets (offset b) (block l b)

theorem layout_exact (l : LinkLayout) :
    (order.flatMap (located l)).map Prod.fst = (List.range 90).map (4 * ·) := by
  cases l <;> decide +kernel

theorem block_decoded (l : LinkLayout) (b : Block) :
    ∀ pair ∈ located l b, decodeAt (image l) pair.1 = some pair.2 := by
  have all : (order.flatMap (located l)).all
      (fun p => decide (decodeAt (image l) p.1 = some p.2)) = true := by
    cases l <;> decide +kernel
  intro pair member
  exact of_decide_eq_true (List.all_eq_true.mp all pair (List.mem_flatMap.mpr ⟨b,all_blocks b,member⟩))

end Discv5.Init.ARM64
