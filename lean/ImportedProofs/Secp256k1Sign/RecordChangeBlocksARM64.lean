import ImportedProofs.Secp256k1Sign.RecordChangeControl
import ImportedProofs.Secp256k1Sign.RecordChangeObserveARM64

namespace Discv5.RecordChange.ARM64

open Arm64
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.Poly1305.ARM64 (decodeAt)
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000

def offset : Block → Nat
  | .enter => 0
  | .select => 64
  | .endpoint => 76
  | .join => 88
  | .entry => 92
  | .check => 116
  | .increment => 120
  | .build => 132
  | .status => 140
  | .emit => 144
  | .done => 152
  | .decrement => 156
  | .restore => 168
  | .exit => 184
  | .call c => site c

def block : Block → List Instr
  | .enter => prepare
  | .select => selectEvent ++ [.bCond .NE 20]
  | .endpoint => endpointArgs
  | .join => [.b 28]
  | .entry => entryArgs
  | .check => [checkStatus false]
  | .increment => adjust (op true)
  | .build => [mov .x0 .x20]
  | .status => [checkStatus true]
  | .emit => [mov .x0 .x28]
  | .done => [.b 32]
  | .decrement => adjust (op false)
  | .restore => restoreArgs
  | .exit => leave
  | .call c => [branch c]

def localSteps (endpoint : Bool) (r : Result) :=
  ((path endpoint r).flatMap block).length

theorem path_bound (endpoint : Bool) (r : Result) :
    localSteps endpoint r ≤ 46 := by
  cases endpoint <;> cases r <;> decide +kernel

def atOffsets : Nat → List Instr → List (Nat × Instr)
  | _, [] => []
  | off, i :: rest => (off,i) :: atOffsets (off + 4) rest

def located (b : Block) := atOffsets (offset b) (block b)

theorem layout_exact : (order.flatMap located).map Prod.fst = (List.range 53).map (4 * ·) := by
  decide +kernel

theorem block_decoded (b : Block) :
    ∀ pair ∈ located b, decodeAt image pair.1 = some pair.2 := by
  have all : (order.flatMap located).all (fun p => decide (decodeAt image p.1 = some p.2)) = true := by
    decide +kernel
  have inside : b ∈ order := by
    cases b <;> first | decide +kernel | rename_i e; cases e <;> decide +kernel
  intro pair member
  exact of_decide_eq_true (List.all_eq_true.mp all pair (List.mem_flatMap.mpr ⟨b,inside,member⟩))

end Discv5.RecordChange.ARM64
