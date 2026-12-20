import Models.Discv5IDSign
import Proofs.Discv5IDVerifyARM64Code

namespace Discv5.IDSign.ARM64
open Arm64
open Crypto.HMACSHA256.ARM64 (saveCode)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine decodeAt)
open Discv5.IDVerify.ARM64 (challengeCode ephemeralCode destinationCode hashCode statusCode leave)

def image (layout : LinkLayout) := routineImage [(bytes layout).toArray]

def prepare : List Instr :=
  [.addSubImm .W64 .SUB .sp .sp 192 false, mov .x19 .x0, mov .x21 .x1,
   mov .x22 .x2, mov .x23 .x3, mov .x24 .x4,
   address .x0 .sp 0, .adr false .x1 (-0x1d0), .moveWide .W64 .MOVZ .x2 27 0]

def arguments : List Instr := [mov .x0 .x19,address .x1 .sp 160,mov .x2 .x24]

def compareKey : Instr := .addSubImm .W64 .SUBS .xzr .x0 4 false

def calls (layout : LinkLayout) : List (Nat × Int) :=
  [(0x40,-0x1270),(0x4c,-0x1270),(0x58,-0x1270),(0x64,-0x1270),
   (0x78,-0x1030),(0x88,signOffset layout)]

set_option maxHeartbeats 7500000
set_option maxRecDepth 18000

theorem linked (layout : LinkLayout) :
    (calls layout).all (fun (off,dst) =>
      decodeAt (image layout) off == some (.bl (BitVec.ofInt 64 (dst - off)))) = true := by
  cases layout <;> decide +kernel

theorem decoded (layout : LinkLayout) :
    checkStraightLine (image layout) 0 (saveCode 96 ++ prepare) = true ∧
    checkStraightLine (image layout) 0x44 challengeCode = true ∧
    checkStraightLine (image layout) 0x50 ephemeralCode = true ∧
    checkStraightLine (image layout) 0x5c destinationCode = true ∧
    checkStraightLine (image layout) 0x68 hashCode = true ∧
    checkStraightLine (image layout) 0x7c arguments = true ∧
    decodeAt (image layout) 0x8c = some compareKey ∧
    decodeAt (image layout) 0x90 = some (.bCond .NE 8) ∧
    checkStraightLine (image layout) 0x94 statusCode = true ∧
    checkStraightLine (image layout) 0x98 leave = true := by
  cases layout <;> decide +kernel

end Discv5.IDSign.ARM64
