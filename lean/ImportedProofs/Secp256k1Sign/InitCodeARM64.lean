import Models.Discv5Init
import ImportedProofs.Secp256k1Sign.WrapperARM64

namespace Discv5.Init.ARM64
open Arm64
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine decodeAt)

def image (layout : LinkLayout) := routineImage [(bytes layout).toArray]
def prepare : List Instr := saveCode 96 ++
  [.addSubImm .W64 .SUB .sp .sp 2160 false, mov .x19 .x0, mov .x21 .x1,
   address .x20 .sp 64, mov .x0 .x20, .moveWide .W64 .MOVZ .x1 2096 0]
def keyArgs : List Instr := [mov .x0 .x19, address .x1 .x20 32]
def keyResult : List Instr := [mov .x9 .x0, .moveWide .W64 .MOVZ .x0 2 0]
def copyArgs : List Instr := [mov .x0 .x20, mov .x1 .x19, .moveWide .W64 .MOVZ .x2 32 0]
def decompressArgs : List Instr := [address .x1 .sp 0]
def hashArgs : List Instr :=
  [address .x0 .sp 0, .moveWide .W64 .MOVZ .x1 64 0, address .x2 .x20 72,
   .moveWide .W64 .MOVZ .x3 1 0]
def limits : List Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset .x19 32), .str .X64 .x9 (.Offset .x20 104),
   .ldp .W64 false .x9 .x10 (.Offset .x19 112),
   .str .X64 .x9 (.Offset .x20 2056), .str .X64 .x10 (.Offset .x20 2064),
   .ldp .W64 false .x9 .x11 (.Offset .x19 128),
   .moveWide .W64 .MOVZ .x10 32 0, .addSubShift .W64 .SUBS .xzr .x9 .x10 .LSL 0,
   .condSelect .W64 .CSEL .x9 .x9 .x10 .LS, .str .X64 .x9 (.Offset .x20 2072),
   .moveWide .W64 .MOVZ .x10 128 0, .addSubShift .W64 .SUBS .xzr .x11 .x10 .LSL 0,
   .condSelect .W64 .CSEL .x11 .x11 .x10 .LS, .str .X64 .x11 (.Offset .x20 2080),
   .ldr .W64 .X64 false .x9 (.Offset .x19 144), .addSubImm .W64 .SUBS .xzr .x9 0 false,
   .condSelect .W64 .CSINC .x9 .xzr .xzr .EQ, .str .X64 .x9 (.Offset .x20 2088),
   mov .x0 .x20, address .x1 .x19 40]
def timers : List Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset .x19 72), .str .X64 .x9 (.Offset .x20 152),
   address .x9 .x9 1000, .str .X64 .x9 (.Offset .x20 160)]
def identityArgs : List Instr :=
  [mov .x0 .x20, .adr false .x1 (-3972), .moveWide .W64 .MOVZ .x2 2 0,
   .adr false .x3 (-3978), .moveWide .W64 .MOVZ .x4 2 0]
def publicArgs : List Instr :=
  [mov .x0 .x20, .adr false .x1 (-3972), .moveWide .W64 .MOVZ .x2 9 0,
   address .x3 .x20 32, .moveWide .W64 .MOVZ .x4 33 0]
def endpointArgs := [mov .x0 .x20, address .x1 .x19 80]
def publishArgs : List Instr :=
  [mov .x0 .x21, mov .x1 .x20, .moveWide .W64 .MOVZ .x2 2096 0]
def clearArgs : List Instr :=
  [.moveWide .W64 .MOVZ .x1 46688 0, .moveWide .W64 .MOVK .x1 3 16]
def leave : List Instr := [address .sp .sp 2160] ++ restoreCode 96

set_option maxHeartbeats 16000000
set_option maxRecDepth 32000

theorem linked (layout : LinkLayout) :
    edges.all (fun edge => decodeAt (image layout) (site edge) ==
      some (.bl (BitVec.ofInt 64 (targetOffset layout edge - site edge)))) = true := by
  cases layout <;> decide +kernel

theorem decoded (layout : LinkLayout) :
    checkStraightLine (image layout) 0 prepare = true ∧
    checkStraightLine (image layout) 56 keyArgs = true ∧
    checkStraightLine (image layout) 68 keyResult = true ∧
    decodeAt (image layout) 76 = some (.cbz .W64 true .x9 252) ∧
    checkStraightLine (image layout) 80 copyArgs = true ∧
    checkStraightLine (image layout) 96 decompressArgs = true ∧
    checkStraightLine (image layout) 104 hashArgs = true ∧
    checkStraightLine (image layout) 124 limits = true ∧
    checkStraightLine (image layout) 208 timers = true ∧
    checkStraightLine (image layout) 224 identityArgs = true ∧
    checkStraightLine (image layout) 248 publicArgs = true ∧
    checkStraightLine (image layout) 272 endpointArgs = true ∧
    decodeAt (image layout) 284 = some (mov .x0 .x20) ∧
    decodeAt (image layout) 292 = some (.cbz .W64 true .x0 36) ∧
    checkStraightLine (image layout) 296 publishArgs = true ∧
    checkStraightLine (image layout) 312 clearArgs = true ∧
    decodeAt (image layout) 324 = some (.moveWide .W64 .MOVZ .x0 0 0) ∧
    checkStraightLine (image layout) 328 leave = true := by
  cases layout <;> decide +kernel

end Discv5.Init.ARM64
