import ImportedProofs.Secp256k1Sign.StepClockFetchX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

def queueCode : List Instr :=
  [⟨.mov .q (.mem (fromReg .r14 8)) (.imm 24),8⟩,
   ⟨.mov .q (.mem (fromReg .r14 16)) (.imm 0),8⟩] ++ rangeCode.take 2

def queueSites := [586,594,602,607].zip queueCode

set_option maxHeartbeats 34000000 in
theorem queue_decoded (l : LinkLayout) : Matches l queueSites := by
  have all : queueSites.all (fun p => decide (decodeAt l p.1 = some p.2)) = true := by
    cases l <;> decide +kernel
  intro p member
  exact of_decide_eq_true (List.all_eq_true.mp all p member)

end Discv5.Step.X86_64
