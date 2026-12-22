import ImportedProofs.Secp256k1Sign.StepShellRunX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

def packetCap : List Instr :=
  [⟨.mov .q (.reg .r8) (.mem (fromReg .r15 48)),4⟩,
   ⟨.bin .cmp .q (.reg .r8) (.imm 1280),7⟩,
   ⟨.jcc .a 533,6⟩]

def packetFit : List Instr :=
  [⟨.lea .q .r9 (fromReg .rdx (-56)),4⟩,
   ⟨.bin .cmp .q (.reg .r8) (.reg .r9),3⟩,
   ⟨.jcc .a 520,6⟩]

def packetV4 : List Instr :=
  [⟨.mov .q (.reg .r8) (.mem (fromReg .r15 24)),4⟩,
   ⟨.bin .cmp .q (.reg .r8) (.imm 4),4⟩,
   ⟨.jcc .e 274,6⟩]

def packetV6 : List Instr :=
  [⟨.bin .cmp .q (.reg .r8) (.imm 6),4⟩,
   ⟨.jcc .e 264,6⟩]

def rejectFamily : List Instr :=
  [⟨.jmp (.rel 491),5⟩]

def nodeFit : List Instr :=
  [⟨.mov .q (.reg .r8) (.mem (fromReg .r15 16)),4⟩,
   ⟨.lea .q .r9 (fromReg .rdx (-24)),4⟩,
   ⟨.bin .cmp .q (.reg .r8) (.reg .r9),3⟩,
   ⟨.jcc .a 458,6⟩]

def nodeDone : List Instr :=
  [⟨.jmp (.rel 221),5⟩]

def endpointV4 : List Instr :=
  [⟨.mov .q (.reg .r8) (.mem (fromReg .r15 24)),4⟩,
   ⟨.bin .cmp .q (.reg .r8) (.imm 4),4⟩,
   ⟨.jcc .e 10,2⟩]

def endpointV6 : List Instr :=
  [⟨.bin .cmp .q (.reg .r8) (.imm 6),4⟩,
   ⟨.jcc .ne 396,6⟩]

def portFit : List Instr :=
  [⟨.bin .cmp .q (.mem (fromReg .r15 16)) (.imm 65536),8⟩,
   ⟨.jcc .ae 382,6⟩]

def endpointDone : List Instr :=
  [⟨.jmp (.rel 145),5⟩]

def keyEmpty : List Instr :=
  [⟨.mov .q (.reg .r8) (.mem (fromReg .r15 16)),4⟩,
   ⟨.bin .test .q (.reg .r8) (.reg .r8),3⟩,
   ⟨.jcc .e 348,6⟩]

def keyCap : List Instr :=
  [⟨.bin .cmp .q (.reg .r8) (.imm 16),4⟩,
   ⟨.jcc .a 338,6⟩]

def valueCap : List Instr :=
  [⟨.mov .q (.reg .r9) (.mem (fromReg .r15 40)),4⟩,
   ⟨.bin .cmp .q (.reg .r9) (.imm 64),4⟩,
   ⟨.jcc .a 324,6⟩]

def valueFit : List Instr :=
  [⟨.lea .q .r10 (fromReg .rdx (-48)),4⟩,
   ⟨.bin .cmp .q (.reg .r9) (.reg .r10),3⟩,
   ⟨.jcc .a 311,6⟩]

def keySetup : List Instr :=
  [⟨.lea .q .rdi (fromReg .r15 24),4⟩,
   ⟨.mov .q (.reg .rsi) (.reg .r8),3⟩]

def guardSites : List (Nat × Instr) :=
  [160,164,171].zip packetCap ++
  [177,181,184].zip packetFit ++
  [190,194,198].zip packetV4 ++
  [204,208].zip packetV6 ++
  [214].zip rejectFamily ++
  [235,239,243,246].zip nodeFit ++
  [252].zip nodeDone ++
  [294,298,302].zip endpointV4 ++
  [304,308].zip endpointV6 ++
  [314,322].zip portFit ++
  [328].zip endpointDone ++
  [349,353,356].zip keyEmpty ++
  [362,366].zip keyCap ++
  [372,376,380].zip valueCap ++
  [386,390,393].zip valueFit ++
  [399,403].zip keySetup

set_option maxHeartbeats 95000000 in
theorem guards_decoded (l : LinkLayout) :
    ∀ p ∈ guardSites, decodeAt l p.1 = some p.2 := by
  have all : guardSites.all (fun p => decide (decodeAt l p.1 = some p.2)) = true := by
    cases l <;> decide +kernel
  intro p member
  exact of_decide_eq_true (List.all_eq_true.mp all p member)

end Discv5.Step.X86_64
