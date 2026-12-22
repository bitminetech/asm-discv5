import ImportedProofs.Secp256k1Sign.StepClockFetchARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

def queueCode : List Instr :=
  [.moveWide .W64 .MOVZ .x9 24 0,
   .str .X64 .x9 (.Offset (.gpr 23) 8),
   .str .X64 .xzr (.Offset (.gpr 23) 16)] ++ rangeCode.take 2

theorem queue_decoded (l : LinkLayout) :
    ((instructions l).drop 135).take 5 = queueCode := rfl

end Discv5.Step.ARM64
