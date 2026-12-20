import ImportedProofs.Secp256k1Sign.RecordChangeControl
import ImportedProofs.Secp256k1Sign.RecordChangeTraceX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeFrameTraceX86_64

namespace Discv5.RecordChange.X86_64

open X86
open Crypto.Poly1305.X86_64 (move)
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000

def offset : Block → Nat
  | .enter => 0
  | .select => 51
  | .endpoint => 58
  | .join => 70
  | .entry => 72
  | .check => 96
  | .increment => 101
  | .build => 105
  | .status => 113
  | .emit => 118
  | .done => 126
  | .decrement => 128
  | .restore => 132
  | .exit => 152
  | .call c => site c

def block : Block → List Instr
  | .enter => prepare
  | .select => selectEvent
  | .endpoint => endpointArgs
  | .join => [⟨.jmp (.rel 24),2⟩]
  | .entry => entryArgs
  | .check => [checkStatus,jumpStatus false]
  | .increment => [adjust true]
  | .build => [move .rdi .rbp]
  | .status => [checkStatus,jumpStatus true]
  | .emit => [move .rdi .r15]
  | .done => [⟨.jmp (.rel 24),2⟩]
  | .decrement => [adjust false]
  | .restore => restoreArgs
  | .exit => leave
  | .call c => [branch c]

def localSteps (endpoint : Bool) (r : Result) :=
  ((path endpoint r).flatMap block).length

theorem path_bound (endpoint : Bool) (r : Result) :
    localSteps endpoint r ≤ 43 := by
  cases endpoint <;> cases r <;> decide +kernel

def atOffsets : Nat → List Instr → List (Nat × Instr)
  | _, [] => []
  | off, i :: rest => (off,i) :: atOffsets (off + i.len) rest

def located (b : Block) := atOffsets (offset b) (block b)

theorem layout_exact : (order.flatMap located).map Prod.fst = offsets := by
  decide +kernel

theorem block_decoded (b : Block) :
    ∀ pair ∈ located b, decodeAt pair.1 = some pair.2 := by
  have all : (order.flatMap located).all (fun p => decide (decodeAt p.1 = some p.2)) = true := by
    decide +kernel
  have inside : b ∈ order := by
    cases b <;> first | decide +kernel | rename_i e; cases e <;> decide +kernel
  intro pair member
  exact of_decide_eq_true (List.all_eq_true.mp all pair (List.mem_flatMap.mpr ⟨b,inside,member⟩))

end Discv5.RecordChange.X86_64
