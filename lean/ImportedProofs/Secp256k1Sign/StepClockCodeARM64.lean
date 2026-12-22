import ImportedProofs.Secp256k1Sign.StepPreflightARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.P256.ModPow.ARM64 (address)

def clockTest : List Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset .x20 0),
   .ldr .W64 .X64 false .x10 (.Offset .x19 152),
   .addSubShift .W64 .SUBS .xzr .x9 .x10 .LSL 0,
   .condSelect .W64 .CSEL .x9 .x9 .x10 .CS]

def clockStores : List Instr :=
  [.str .X64 .x9 (.Offset .x19 152),.str .X64 .x9 (.Offset (.gpr 22) 24),
   .str .X64 .x19 (.Offset (.gpr 22) 8),.str .X64 (.gpr 23) (.Offset (.gpr 22) 16),
   mov .x0 .x19,address .x1 .x20 8]

theorem clock_decoded (l : LinkLayout) :
    ((instructions l).drop 124).take 10 = clockTest ++ clockStores := rfl

end Discv5.Step.ARM64
