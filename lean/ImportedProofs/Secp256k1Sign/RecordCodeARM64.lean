import Models.Discv5RecordBuild
import ImportedProofs.Secp256k1Sign.WrapperARM64

namespace Discv5.RecordBuild.ARM64
open Arm64
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine decodeAt)

def image (layout : LinkLayout) := routineImage [(bytes layout).toArray]
def prepare : List Instr := saveCode 96 ++
  [.addSubImm .W64 .SUB .sp .sp 2112 false, mov .x19 .x0, address .x0 .sp 0,
   .ldr .W64 .X64 false .x1 (.Offset .x19 104)]
def table : List Instr :=
  [.ldr .W64 .X64 false .x21 (.Offset .x19 496), address .x22 .x19 504]
def keyArgs : List Instr :=
  [address .x1 .x22 8, .ldr .W32 .B8 false .x2 (.Offset .x22 0)]
def valueArgs : List Instr :=
  [address .x1 .x22 24, .ldr .W32 .B8 false .x2 (.Offset .x22 1)]
def advance : List Instr :=
  [address .x22 .x22 96, .addSubImm .W64 .SUBS .x21 .x21 1 false]
def measurePayload : List Instr :=
  [address .x9 .sp 0, .addSubShift .W64 .SUB .x20 .x0 .x9 .LSL 0, .moveWide .W64 .MOVZ .x0 4 0,
   .addSubImm .W64 .SUBS .xzr .x20 233 false]
def contentArgs : List Instr :=
  [address .x0 .sp 1408, mov .x1 .x20, .moveWide .W64 .MOVZ .x2 192 0]
def copyArgs : List Instr := [address .x1 .sp 0, mov .x2 .x20]
def digestArgs : List Instr :=
  [address .x22 .sp 1408, .addSubShift .W64 .SUB .x22 .x0 .x22 .LSL 0,
   address .x0 .sp 1408, mov .x1 .x22, address .x2 .sp 1776, .moveWide .W64 .MOVZ .x3 1 0]
def signArgs : List Instr := [address .x0 .x19 0,address .x1 .sp 1776,address .x2 .sp 1712]
def recordArgs : List Instr :=
  [address .x0 .sp 1808, address .x1 .x20 66, .moveWide .W64 .MOVZ .x2 192 0]
def signatureArgs : List Instr := [address .x1 .sp 1712, .moveWide .W64 .MOVZ .x2 64 0]
def measureRecord : List Instr :=
  [address .x2 .sp 1808, .addSubShift .W64 .SUB .x2 .x0 .x2 .LSL 0, mov .x9 .x0,
   .moveWide .W64 .MOVZ .x0 4 0, .addSubImm .W64 .SUBS .xzr .x2 300 false]
def publishArgs : List Instr :=
  [.str .X64 .x2 (.Offset .x19 184), address .x0 .x19 192, address .x1 .sp 1808]
def leave : List Instr := [address .sp .sp 2112] ++ restoreCode 96

set_option maxHeartbeats 16000000
set_option maxRecDepth 32000

theorem linked (layout : LinkLayout) :
    edges.all (fun edge => decodeAt (image layout) (site edge) ==
      some (.bl (BitVec.ofInt 64 (targetOffset layout edge - site edge)))) = true := by
  cases layout <;> decide +kernel

theorem decoded (layout : LinkLayout) :
    checkStraightLine (image layout) 0 prepare = true ∧
    checkStraightLine (image layout) 0x30 table = true ∧
    decodeAt (image layout) 0x38 = some (.cbz .W64 false .x21 40) ∧
    checkStraightLine (image layout) 0x3c keyArgs = true ∧
    checkStraightLine (image layout) 0x48 valueArgs = true ∧
    checkStraightLine (image layout) 0x54 advance = true ∧
    decodeAt (image layout) 0x5c = some (.bCond .NE (-32)) ∧
    checkStraightLine (image layout) 0x60 measurePayload = true ∧
    decodeAt (image layout) 0x70 = some (.bCond .HI 176) ∧
    checkStraightLine (image layout) 0x74 contentArgs = true ∧
    checkStraightLine (image layout) 0x84 copyArgs = true ∧
    checkStraightLine (image layout) 0x90 digestArgs = true ∧
    checkStraightLine (image layout) 0xac signArgs = true ∧
    decodeAt (image layout) 0xbc = some IDSign.ARM64.compareKey ∧
    decodeAt (image layout) 0xc0 = some (.bCond .NE 8) ∧
    decodeAt (image layout) 0xc4 = some (.moveWide .W64 .MOVZ .x0 2 0) ∧
    decodeAt (image layout) 0xc8 = some (.cbz .W64 true .x0 88) ∧
    checkStraightLine (image layout) 0xcc recordArgs = true ∧
    checkStraightLine (image layout) 0xdc signatureArgs = true ∧
    checkStraightLine (image layout) 0xe8 copyArgs = true ∧
    checkStraightLine (image layout) 0xf4 measureRecord = true ∧
    decodeAt (image layout) 0x108 = some (.bCond .HI 24) ∧
    checkStraightLine (image layout) 0x10c publishArgs = true ∧
    decodeAt (image layout) 0x11c = some (.moveWide .W64 .MOVZ .x0 0 0) ∧
    checkStraightLine (image layout) 0x120 leave = true := by
  cases layout <;> decide +kernel

end Discv5.RecordBuild.ARM64
