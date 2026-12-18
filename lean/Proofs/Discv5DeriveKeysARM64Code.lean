import Models.Discv5DeriveKeysNativeImage
import ImportedProofs.Secp256k1ECDH.ARM64.Front

namespace Discv5.DeriveKeys.ARM64

open Arm64
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine decodeAt)

def image (layout : LinkLayout) := routineImage [(bytes layout).toArray]

def address (dst src : Reg) (off : BitVec 12) : Instr := .addSubImm .W64 .ADD dst src off false

def literal (dst : Reg) (v : BitVec 16) : Instr := .moveWide .W64 .MOVZ dst v 0

def header (base : Reg) (start : BitVec 64) (capacity : BitVec 16) : List Instr :=
  [literal .x17 capacity, .str .W64 .x17 (.Offset base start),
   literal .x17 24, .str .W64 .x17 (.Offset base (start + 8))]

def entryCode : List Instr := saveCode 96 ++
  [.addSubImm .W64 .SUB .sp .sp 752 false,
   mov .x19 .x0, mov .x20 .x1, mov .x21 .x2, mov .x22 .x3, mov .x23 .x4,
   literal .x9 33, .str .W64 .x9 (.Offset .sp 16)] ++ header .sp 0 64 ++
  [mov .x0 .x20, mov .x1 .x19, address .x2 .sp 24]

def testCode : List Instr := [mov .x9 .x0, literal .x0 2]

def statusBranch : Instr := .cbz .W64 true .x9 0xec

def saltCode : List Instr :=
  [literal .x9 63, .str .W64 .x9 (.Offset .sp 80)] ++ header .sp 64 88 ++
  [address .x0 .sp 88, mov .x1 .x21, literal .x2 63]

def extractCode : List Instr :=
  [literal .x9 136, .str .W64 .x9 (.Offset .sp 152),
   literal .x9 32, .str .W64 .x9 (.Offset .sp 304)] ++ header .sp 288 56 ++
  [address .x0 .sp 64, address .x1 .sp 0, address .x2 .sp 152, address .x3 .sp 312]

def labelCode : List Instr :=
  [literal .x9 90, .str .W64 .x9 (.Offset .sp 360)] ++ header .sp 344 120 ++
  [address .x0 .sp 368, .adr false .x1 (-0x128), literal .x2 26]

def idsCode : List Instr := [mov .x1 .x22, literal .x2 64]

def expandCode : List Instr :=
  [literal .x9 32, .str .W64 .x9 (.Offset .sp 464),
   literal .x9 224, .str .W64 .x9 (.Offset .sp 472),
   address .x9 .sp 696, .str .W64 .xzr (.Offset .x9 16)] ++ header .x9 0 56 ++
  [address .x0 .sp 288, address .x1 .sp 344, address .x2 .sp 464,
   address .x3 .sp 472, address .x4 .sp 696]

def publishCode : List Instr :=
  [address .x9 .sp 720, .ldp .W64 false .x10 .x11 (.Offset .x9 0),
   .stp .W64 .x10 .x11 (.Offset .x23 0), .ldp .W64 false .x10 .x11 (.Offset .x9 16),
   .stp .W64 .x10 .x11 (.Offset .x23 16), literal .x0 0]

def leave : List Instr := [address .sp .sp 752] ++ restoreCode 96

set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

theorem image_extent (layout : LinkLayout) : (bytes layout).length = extent := by
  cases layout <;> decide +kernel

theorem body_decoded (layout : LinkLayout) :
    checkStraightLine (image layout) 0 entryCode = true ∧
    checkStraightLine (image layout) 0x5c testCode = true ∧
    decodeAt (image layout) 0x64 = some statusBranch ∧
    checkStraightLine (image layout) 0x68 saltCode = true ∧
    checkStraightLine (image layout) 0x90 extractCode = true ∧
    checkStraightLine (image layout) 0xc4 labelCode = true ∧
    checkStraightLine (image layout) 0xec idsCode = true ∧
    checkStraightLine (image layout) 0xf8 expandCode = true ∧
    checkStraightLine (image layout) 0x138 publishCode = true ∧
    checkStraightLine (image layout) 0x150 leave = true := by
  cases layout <;> decide +kernel

def callEdges (layout : LinkLayout) : List (Nat × Int) :=
  callSites.zip [ecdhOffset layout, copyOffset, extractOffset layout, copyOffset, copyOffset,
    expandOffset layout]

theorem linked_calls (layout : LinkLayout) :
    (callEdges layout).all (fun (pc, target) =>
      decodeAt (image layout) pc == some (.bl (BitVec.ofInt 64 (target - pc)))) = true := by
  cases layout <;> decide +kernel

end Discv5.DeriveKeys.ARM64
