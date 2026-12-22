import ImportedProofs.Secp256k1Sign.StepGuardX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

def clockTest : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (fromReg .rbp 0)),4⟩,
   ⟨.mov .q (.reg .rcx) (.mem (fromReg .rbx 152)),7⟩,
   ⟨.bin .cmp .q (.reg .rax) (.reg .rcx),3⟩,⟨.cmov .b .q .rax (.reg .rcx),4⟩]

def clockStores : List Instr :=
  [⟨.mov .q (.mem (fromReg .rbx 152)) (.reg .rax),7⟩,
   ⟨.mov .q (.mem (fromReg .r13 24)) (.reg .rax),4⟩,
   ⟨.mov .q (.mem (fromReg .r13 8)) (.reg .rbx),4⟩,
   ⟨.mov .q (.mem (fromReg .r13 16)) (.reg .r14),4⟩,
   ⟨.mov .q (.reg .rdi) (.reg .rbx),3⟩,⟨.lea .q .rsi (fromReg .rbp 8),4⟩]

def clockSites := [537,541,548,551,555,562,566,570,574,577].zip (clockTest ++ clockStores)

set_option maxHeartbeats 34000000 in
theorem clock_decoded (l : LinkLayout) :
    ∀ p ∈ clockSites, decodeAt l p.1 = some p.2 := by
  have all : clockSites.all (fun p => decide (decodeAt l p.1 = some p.2)) = true := by
    cases l <;> decide +kernel
  intro p member
  exact of_decide_eq_true (List.all_eq_true.mp all p member)

end Discv5.Step.X86_64
