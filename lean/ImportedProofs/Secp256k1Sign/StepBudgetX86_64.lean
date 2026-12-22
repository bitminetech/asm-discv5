import ImportedProofs.Secp256k1Sign.StepCallX86_64
import ImportedProofs.Secp256k1Sign.RecordEntryX86_64
import Proofs.Discv5StepCapacity

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

def headerCode : List Instr :=
  [⟨.mov .d (.reg .rax) (.imm 1),5⟩,⟨.mov .q (.reg .rcx) (.mem (fromReg .r14 0)),3⟩,
   ⟨.bin .sub .q (.reg .rcx) (.imm 24),4⟩,⟨.jcc .b 201,6⟩]

def fixedCode : List Instr :=
  [⟨.bin .sub .q (.reg .rcx) (.imm 32768),7⟩,⟨.jcc .b 188,6⟩]

def slotsCode : List Instr :=
  [⟨.shift .shr .q (.reg .rcx) (.imm8 14),4⟩,
   ⟨.bin .cmp .q (.reg .rcx) (.mem (fromReg .rsp 8)),5⟩,⟨.jcc .b 173,6⟩]

def budgetSites := [491,496,499,503,509,516,522,526,531].zip (headerCode ++ fixedCode ++ slotsCode)

set_option maxHeartbeats 34000000 in
theorem budget_decoded (l : LinkLayout) :
    ∀ p ∈ budgetSites, decodeAt l p.1 = some p.2 := by
  have all : budgetSites.all (fun p => decide (decodeAt l p.1 = some p.2)) = true := by
    cases l <;> decide +kernel
  intro p member
  exact of_decide_eq_true (List.all_eq_true.mp all p member)

end Discv5.Step.X86_64
