import ImportedProofs.Secp256k1Sign.StepLoopX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

open Crypto.Poly1305.X86_64 (move)

def issue : List Instr :=
  [⟨.mov .q (.mem (fromReg .rsp 16)) (.reg .r15),5⟩,advance,
   ⟨.mov .q (.reg .rsi) (.mem (fromReg .rsp 16)),5⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rsi 8)),4⟩,
   move .rdi .r13]

def chooseCode (tag dist : Word) : List Instr :=
  [⟨.bin .cmp .q (.reg .rax) (.imm tag),4⟩,⟨.jcc .ne dist,2⟩]

def changeCode : List Instr :=
  [⟨.bin .cmp .q (.reg .rax) (.imm 5),4⟩,⟨.jcc .a (-75),2⟩]

def queryCode : List Instr := [⟨.bin .add .q (.reg .rsi) (.imm 16),4⟩]

def dispatchSites :=
  [616,621,624,629,633,636,640,647,649,653,660,662,666,668,677,679,683,690].zip
    (issue ++ chooseCode 1 7 ++ ([⟨.jmp (.rel (-39)),2⟩] : List Instr) ++
     chooseCode 2 7 ++ ([⟨.jmp (.rel (-52)),2⟩] : List Instr) ++
     chooseCode 3 11 ++ queryCode ++ ([⟨.jmp (.rel (-69)),2⟩] : List Instr) ++
     changeCode ++ ([⟨.jmp (.rel (-82)),2⟩] : List Instr))

set_option maxHeartbeats 65000000 in
theorem dispatch_decoded (l : LinkLayout) : Matches l dispatchSites := by
  have all : dispatchSites.all (fun p => decide (decodeAt l p.1 = some p.2)) = true := by
    cases l <;> decide +kernel
  intro p member
  exact of_decide_eq_true (List.all_eq_true.mp all p member)

end Discv5.Step.X86_64
