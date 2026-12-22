import Models.Discv5OnDatagramImage
import ImportedProofs.Secp256k1Sign.WrapperARM64

namespace Discv5.OnDatagram.ARM64
open Arm64
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine decodeAt)

def image (layout : LinkLayout) := routineImage [(bytes layout).toArray]

set_option maxHeartbeats 16000000
set_option maxRecDepth 32000

theorem linked (layout : LinkLayout) :
    edges.all (fun edge => decodeAt (image layout) (site edge) ==
      some (.bl (BitVec.ofInt 64 (targetOffset layout edge - site edge)))) = true := by
  cases layout <;> decide +kernel

def instructions (layout : LinkLayout) : List Instr := saveCode 96 ++
  [mov (.gpr 28) .x0,
   mov .x19 .x1,
   .addSubImm .W64 .ADD .x0 (.gpr 28) 32 false,
   .addSubImm .W64 .ADD .x1 .x19 16 false,
   .moveWide .W64 .MOVZ .x2 32 0,
   .bl (BitVec.ofInt 64 (targetOffset layout .copyEndpoint - site .copyEndpoint)),
   .ldr .W64 .X64 false .x9 (.Offset (.gpr 28) 40),
   .addSubImm .W64 .SUBS .xzr .x9 4 false,
   .bCond .NE 12,
   .str .W32 .xzr (.Offset (.gpr 28) 52),
   .str .X64 .xzr (.Offset (.gpr 28) 56),
   .moveWide .W64 .MOVZ .x20 8080 0,
   .addSubShift .W64 .ADD .x20 (.gpr 28) .x20 .LSL 0,
   .ldr .W64 .X64 false .x9 (.Offset .x19 48),
   .str .X64 .x9 (.Offset .x20 16),
   .moveWide .W64 .MOVZ (.gpr 17) 1304 0,
   .str .X64 (.gpr 17) (.Offset .x20 0),
   .moveWide .W64 .MOVZ (.gpr 17) 24 0,
   .str .X64 (.gpr 17) (.Offset .x20 8),
   .addSubImm .W64 .ADD .x0 .x20 24 false,
   .addSubImm .W64 .ADD .x1 .x19 56 false,
   .ldr .W64 .X64 false .x2 (.Offset .x19 48),
   .bl (BitVec.ofInt 64 (targetOffset layout .copyPacket - site .copyPacket)),
   mov .x0 .x20,
   .ldr .W64 .X64 false .x9 (.Offset (.gpr 28) 8),
   .addSubImm .W64 .ADD .x1 .x9 72 false,
   .addSubImm .W64 .ADD .x2 (.gpr 28) 136 false,
   .bl (BitVec.ofInt 64 (targetOffset layout .packetDecode - site .packetDecode)),
   .cbz .W64 true .x0 76,
   .moveWide .W64 .MOVZ .x9 5472 0,
   .addSubShift .W64 .ADD .x9 (.gpr 28) .x9 .LSL 0,
   .str .X64 .xzr (.Offset .x9 16),
   .moveWide .W64 .MOVZ (.gpr 17) 1304 0,
   .str .X64 (.gpr 17) (.Offset .x9 0),
   .moveWide .W64 .MOVZ (.gpr 17) 24 0,
   .str .X64 (.gpr 17) (.Offset .x9 8),
   .ldr .W64 .X64 false .x21 (.Offset (.gpr 28) 168),
   mov .x0 (.gpr 28),
   .addSubImm .W64 .SUBS .xzr .x21 0 false,
   .bCond .NE 12,
   .bl (BitVec.ofInt 64 (targetOffset layout .messagePacket - site .messagePacket)),
   .b 24,
   .addSubImm .W64 .SUBS .xzr .x21 1 false,
   .bCond .NE 12,
   .bl (BitVec.ofInt 64 (targetOffset layout .whoareyou - site .whoareyou)),
   .b 8,
   .bl (BitVec.ofInt 64 (targetOffset layout .handshake - site .handshake))] ++ restoreCode 96

theorem decoded (layout : LinkLayout) :
    (instructions layout).length * 4 = extent ∧
    (List.range (instructions layout).length).all (fun i =>
      decodeAt (image layout) (4 * i) == (instructions layout)[i]?) = true := by
  cases layout <;> decide +kernel

end Discv5.OnDatagram.ARM64
