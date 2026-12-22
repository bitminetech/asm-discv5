import ImportedProofs.Secp256k1Sign.StepClassifyX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

def advance : Instr := ⟨.bin .add .q (.reg .r15) (.mem (fromReg .r15 0)),3⟩
def increment : Instr := ⟨.un .inc .q (.mem (fromReg .rsp 8)),5⟩
def nextCode : List Instr := [advance,increment,⟨.jmp (.rel (-414)),5⟩]

set_option maxHeartbeats 34000000 in
theorem next_decoded (l : LinkLayout) :
    ∀ p ∈ [478,481,486].zip nextCode, decodeAt l p.1 = some p.2 := by
  have all : ([478,481,486].zip nextCode).all (fun p => decide (decodeAt l p.1 = some p.2)) = true := by
    cases l <;> decide +kernel
  intro p member
  exact of_decide_eq_true (List.all_eq_true.mp all p member)

end Discv5.Step.X86_64
