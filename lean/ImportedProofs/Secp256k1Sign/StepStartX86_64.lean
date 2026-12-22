import ImportedProofs.Secp256k1Sign.StepBudgetX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

open Crypto.Poly1305.X86_64 (callerEnter move)

def args : List Instr :=
  [move .rbx .rdi,move .rbp .rsi,move .r12 .rdx,move .r13 .rcx,move .r14 .r8,
   ⟨.mov .d (.reg .rax) (.imm 1),5⟩]

def prepare := callerEnter 24 4 ++ args

def scratchTest : List Instr :=
  [⟨.bin .cmp .q (.mem (fromReg .r13 0)) (.imm 65536),8⟩,⟨.jcc .b 662,6⟩]

def rangeCode : List Instr :=
  [⟨.mov .q (.reg .r15) (.mem (fromReg .r12 8)),5⟩,
   ⟨.bin .add .q (.reg .r15) (.reg .r12),3⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .r12 16)),5⟩,
   ⟨.bin .add .q (.reg .rax) (.reg .r15),3⟩,
   ⟨.mov .q (.mem (fromReg .rsp 0)) (.reg .rax),4⟩,
   ⟨.mov .q (.mem (fromReg .rsp 8)) (.imm 0),9⟩]

def startSites :=
  [0,1,2,4,6,8,10,14,17,20,23,26,29,34,42,48,53,56,61,64,68].zip
    (prepare ++ scratchTest ++ rangeCode)

set_option maxHeartbeats 38000000 in
theorem start_decoded (l : LinkLayout) :
    ∀ p ∈ startSites, decodeAt l p.1 = some p.2 := by
  have all : startSites.all (fun p => decide (decodeAt l p.1 = some p.2)) = true := by
    cases l <;> decide +kernel
  intro p member
  exact of_decide_eq_true (List.all_eq_true.mp all p member)

end Discv5.Step.X86_64
