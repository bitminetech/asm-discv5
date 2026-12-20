import ImportedProofs.Secp256k1Sign.RecordChangeCodeARM64

namespace Discv5.RecordChange.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (decodeAt)
open Discv5.Baseline (Address)

def checkStatus (built : Bool) : Instr := .cbz .W64 true .x0 (if built then 16 else 52)

theorem status_decoded (built : Bool) :
    decodeAt image (if built then 140 else 116) = some (checkStatus built) := by
  cases built
  · exact decoded.2.2.2.2.2.2.1
  · exact decoded.2.2.2.2.2.2.2.2.1

theorem status_effect (s : State) (built : Bool) (base : Address)
    (pc : s.pc = base + (if built then 140 else 116)) :
    runDecoded [checkStatus built] s =
      s.setPC (base + if s.readReg64 .x0 = 0#64 then (if built then 144 else 120)
        else (if built then 156 else 168)) := by
  have jump : runDecoded [checkStatus built] s =
      if s.readReg64 .x0 == 0 then s.advancePC else
      s.setPC (s.pc + if built then 16 else 52) := by
    simp [checkStatus,runDecoded,execInstWithSvc,State.readReg]
  rw [jump]
  cases built <;> by_cases h : s.readReg64 .x0 = 0#64 <;>
    simp [h,State.advancePC,State.setPC,pc,BitVec.add_assoc]

end Discv5.RecordChange.ARM64
