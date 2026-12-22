import ImportedProofs.Secp256k1Sign.StepLoopARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.P256.ModPow.ARM64 (address)

def issue : List Instr :=
  [mov (.gpr 27) (.gpr 24),
   .ldr .W64 .X64 false .x9 (.Offset (.gpr 27) 0),
   .addSubShift .W64 .ADD (.gpr 24) (.gpr 24) .x9 .LSL 0,
   .ldr .W64 .X64 false .x9 (.Offset (.gpr 27) 8),
   mov .x0 (.gpr 22),mov .x1 (.gpr 27)]

def chooseCode (tag : BitVec 12) (dist : Word) : List Instr :=
  [.addSubImm .W64 .SUBS .xzr .x9 tag false,.bCond .NE dist]

def changeCode : List Instr :=
  [.addSubImm .W64 .SUBS .xzr .x9 5 false,.bCond .HI (-88)]

def queryCode : List Instr := [address .x1 (.gpr 27) 16]

def dispatchCode (l : LinkLayout) :=
  issue ++ chooseCode 1 12 ++ [branch l .datagram,.b (-44)] ++
  chooseCode 2 12 ++ [branch l .addNode,.b (-60)] ++
  chooseCode 3 16 ++ queryCode ++ [branch l .lookup,.b (-80)] ++
  changeCode ++ [branch l .change,.b (-96)]

theorem dispatch_decoded (l : LinkLayout) :
    ((instructions l).drop 142).take 23 = dispatchCode l := rfl

end Discv5.Step.ARM64
