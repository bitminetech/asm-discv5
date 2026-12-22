import ImportedProofs.Secp256k1Sign.StepTestX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

def remainingCode : List Instr :=
  [⟨.mov .q (.reg .rcx) (.mem (fromReg .rsp 0)),4⟩,
   ⟨.bin .sub .q (.reg .rcx) (.reg .r15),3⟩,
   ⟨.bin .cmp .q (.reg .rcx) (.imm 16),4⟩,⟨.jcc .b 601,6⟩]
def sizeCode : List Instr :=
  [⟨.mov .q (.reg .rdx) (.mem (fromReg .r15 0)),3⟩,
   ⟨.bin .cmp .q (.reg .rdx) (.imm 16),4⟩,⟨.jcc .b 588,6⟩]
def alignCode : List Instr := [⟨.bin .test .b (.reg .rdx) (.imm 7),3⟩,⟨.jcc .ne 579,6⟩]
def boundCode : List Instr := [⟨.bin .cmp .q (.reg .rdx) (.reg .rcx),3⟩,⟨.jcc .a 570,6⟩]
def kindCode : List Instr := [⟨.mov .q (.reg .rcx) (.mem (fromReg .r15 8)),4⟩]

def headerSites := [92,96,99,103,109,112,116,122,125,131,134,140].zip
  (remainingCode ++ sizeCode ++ alignCode ++ boundCode ++ kindCode)

set_option maxHeartbeats 32000000 in
theorem header_decoded (l : LinkLayout) :
    ∀ p ∈ headerSites, decodeAt l p.1 = some p.2 := by
  have all : headerSites.all (fun p => decide (decodeAt l p.1 = some p.2)) = true := by
    cases l <;> decide +kernel
  intro p member
  exact of_decide_eq_true (List.all_eq_true.mp all p member)

end Discv5.Step.X86_64
