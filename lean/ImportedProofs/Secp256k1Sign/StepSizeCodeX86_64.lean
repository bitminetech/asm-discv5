import ImportedProofs.Secp256k1Sign.StepAdvanceX86_64
import ImportedProofs.Secp256k1Sign.StepMinimum

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

def sizeOffset : Tag → Nat
  | .datagram => 150
  | .addNode => 225
  | .lookup => 263
  | .endpoint => 284
  | .entry => 339
  | .opened => 436

def fieldOffset (t : Tag) := sizeOffset t + 10
def shortDelta (t : Tag) : Word := BitVec.ofNat 64 (710 - fieldOffset t)
def minimumCode (t : Tag) : List Instr :=
  [⟨.bin .cmp .q (.reg .rdx) (.imm (BitVec.ofNat 64 t.minimum)),4⟩,
   ⟨.jcc .b (shortDelta t),6⟩]
def finishSimple : Tag → Instr
  | .lookup => ⟨.jmp (.rel 200),5⟩
  | _ => ⟨.jmp (.rel 30),2⟩
def shellLow : List Instr :=
  [⟨.bin .cmp .q (.reg .rcx) (.imm 7),4⟩,⟨.jcc .b 252,6⟩]
def shellHigh : List Instr :=
  [⟨.bin .cmp .q (.reg .rcx) (.imm 8),4⟩,⟨.jcc .a 242,6⟩]
def shellSize : List Instr :=
  [⟨.bin .cmp .q (.reg .rdx) (.imm 24),4⟩,⟨.jcc .b 232,6⟩]

def lengthSites : List (Nat × Instr) :=
  (tags.flatMap fun t => [sizeOffset t,sizeOffset t+4].zip (minimumCode t)) ++
    [(273,finishSimple .lookup),(446,finishSimple .opened)] ++
    [448,452,458,462,468,472].zip (shellLow ++ shellHigh ++ shellSize)

set_option maxHeartbeats 40000000 in
theorem lengths_decoded (l : LinkLayout) :
    ∀ p ∈ lengthSites, decodeAt l p.1 = some p.2 := by
  have all : lengthSites.all (fun p => decide (decodeAt l p.1 = some p.2)) = true := by
    cases l <;> decide +kernel
  intro p member
  exact of_decide_eq_true (List.all_eq_true.mp all p member)

end Discv5.Step.X86_64
