import Models.Discv5RecordChange
import ImportedProofs.Secp256k1Sign.WrapperARM64

namespace Discv5.RecordChange.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine decodeAt)

set_option maxHeartbeats 6000000
set_option maxRecDepth 32000

def image := routineImage [bytes.toArray]

def prepare : List Instr := saveCode 96 ++
  [mov .x28 .x0, mov .x19 .x1, .ldr .W64 .X64 false .x20 (.Offset .x28 8),
   .moveWide .W64 .MOVZ .x21 11016 0, .addSubShift .W64 .ADD .x21 .x28 .x21 .LSL 0,
   mov .x0 .x21, address .x1 .x20 496, .moveWide .W64 .MOVZ .x2 1544 0]

def selectEvent : List Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset .x19 8), .addSubImm .W64 .SUBS .xzr .x9 4 false]

def endpointArgs := [mov .x0 .x20, address .x1 .x19 16]
def entryArgs : List Instr :=
  [mov .x0 .x20, address .x1 .x19 24, .ldr .W64 .X64 false .x2 (.Offset .x19 16),
   address .x3 .x19 48, .ldr .W64 .X64 false .x4 (.Offset .x19 40)]

def adjust (op : AddSubOp) : List Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset .x20 104), .addSubImm .W64 op .x9 .x9 1 false,
   .str .X64 .x9 (.Offset .x20 104)]

def restoreArgs : List Instr :=
  [address .x0 .x20 496, mov .x1 .x21, .moveWide .W64 .MOVZ .x2 1544 0]

theorem decoded :
    checkStraightLine image 0 prepare = true ∧
    checkStraightLine image 64 selectEvent = true ∧
    decodeAt image 72 = some (.bCond .NE 20) ∧
    checkStraightLine image 76 endpointArgs = true ∧
    decodeAt image 88 = some (.b 28) ∧
    checkStraightLine image 92 entryArgs = true ∧
    decodeAt image 116 = some (.cbz .W64 true .x0 52) ∧
    checkStraightLine image 120 (adjust .ADD ++ [mov .x0 .x20]) = true ∧
    decodeAt image 140 = some (.cbz .W64 true .x0 16) ∧
    decodeAt image 144 = some (mov .x0 .x28) ∧
    decodeAt image 152 = some (.b 32) ∧
    checkStraightLine image 156 (adjust .SUB ++ restoreArgs) = true ∧
    checkStraightLine image 184 (restoreCode 96) = true := by decide +kernel

def branch (e : Call) : Instr :=
  .bl (-BitVec.ofNat 64 (distance e) - BitVec.ofNat 64 (site e))

theorem call_decoded (e : Call) : decodeAt image (site e) = some (branch e) := by
  cases e <;> decide +kernel

theorem call_effect (e : Call) (base : BitVec 64) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (site e)) :
    runDecoded [branch e] s =
      (s.writeReg64 .lr (s.pc + 4)).setPC (base - BitVec.ofNat 64 (distance e)) := by
  simp only [branch,runDecoded,Arm64.execInstWithSvc]
  apply congrArg ((s.writeReg64 .lr (s.pc + 4)).setPC)
  rw [pc]
  bv_omega

end Discv5.RecordChange.ARM64
