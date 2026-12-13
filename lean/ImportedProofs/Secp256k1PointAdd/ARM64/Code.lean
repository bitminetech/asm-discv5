import ImportedProofs.Secp256k1PointAdd.Plan
import Proofs.P256ModPow.ARMCode
import Proofs.Poly1305.ARM64Replay

namespace Discv5.Imported.Secp256k1PointAdd.ARM64

open Crypto.P256.ModPow.ARM64 (address)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.Poly1305.ARM64 (routineImage decodeAt checkStraightLine)

def modulusOffset : Nat := 0xbd8
def b3Offset : Nat := 0xce8

def childOffset : Operation → Nat
  | .mul => 0x7b0
  | .add => 0xb20
  | .sub => 0xb80

def copy32 (source destination : Arm64.Reg) (sourceOffset destinationOffset : Nat) : List Arm64.Instr :=
  [address .x13 source sourceOffset, address .x14 destination destinationOffset,
   .ldp .W64 false .x9 .x10 (.Offset .x13 0),
   .ldp .W64 false .x11 .x12 (.Offset .x13 16),
   .stp .W64 .x9 .x10 (.Offset .x14 0),
   .stp .W64 .x11 .x12 (.Offset .x14 16)]

def entry : List Arm64.Instr :=
  saveCode 96 ++
    [.addSubImm .W64 .SUB .sp .sp 448 false, mov .x19 .x0,
     .adr false .x28 0xbb4, .adr false .x27 0xcc0] ++
    ([0, 32, 64].flatMap fun offset => copy32 .x1 .sp offset offset) ++
    [0, 32, 64].flatMap fun offset => copy32 .x2 .sp offset (96 + offset)

def operandAddress (destination : Arm64.Reg) : Operand → Arm64.Instr
  | .localSlot slot => address destination .sp slot.offset
  | .b3 => mov destination .x27

def arguments (stage : Stage) : List Arm64.Instr :=
  [address .x0 .sp stage.result.offset, operandAddress .x1 stage.left,
   operandAddress .x2 stage.right, mov .x3 .x28]

def call (stage : Stage) (offset : Nat) : Arm64.Instr :=
  .bl (BitVec.ofNat 64 (childOffset stage.operation - offset))

def exit : List Arm64.Instr :=
  copy32 .sp .x19 352 0 ++ copy32 .sp .x19 384 32 ++ copy32 .sp .x19 416 64 ++
    address .sp .sp 448 :: restoreCode 96

def words : List (BitVec 32) :=
  [0xa9ba7bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90363f7, 0xa9046bf9,
   0xa90573fb, 0xd10703ff, 0xaa0003f3, 0x10005dbc, 0x1000661b, 0x9100002d,
   0x910003ee, 0xa94029a9, 0xa94131ab, 0xa90029c9, 0xa90131cb, 0x9100802d,
   0x910083ee, 0xa94029a9, 0xa94131ab, 0xa90029c9, 0xa90131cb, 0x9101002d,
   0x910103ee, 0xa94029a9, 0xa94131ab, 0xa90029c9, 0xa90131cb, 0x9100004d,
   0x910183ee, 0xa94029a9, 0xa94131ab, 0xa90029c9, 0xa90131cb, 0x9100804d,
   0x910203ee, 0xa94029a9, 0xa94131ab, 0xa90029c9, 0xa90131cb, 0x9101004d,
   0x910283ee, 0xa94029a9, 0xa94131ab, 0xa90029c9, 0xa90131cb, 0x910303e0,
   0x910003e1, 0x910183e2, 0xaa1c03e3, 0x940001b9, 0x910383e0, 0x910083e1,
   0x910203e2, 0xaa1c03e3, 0x940001b4, 0x910403e0, 0x910103e1, 0x910283e2,
   0xaa1c03e3, 0x940001af, 0x910483e0, 0x910003e1, 0x910083e2, 0xaa1c03e3,
   0x94000286, 0x910503e0, 0x910183e1, 0x910203e2, 0xaa1c03e3, 0x94000281,
   0x910483e0, 0x910483e1, 0x910503e2, 0xaa1c03e3, 0x940001a0, 0x910503e0,
   0x910303e1, 0x910383e2, 0xaa1c03e3, 0x94000277, 0x910483e0, 0x910483e1,
   0x910503e2, 0xaa1c03e3, 0x9400028a, 0x910503e0, 0x910083e1, 0x910103e2,
   0xaa1c03e3, 0x9400026d, 0x910583e0, 0x910203e1, 0x910283e2, 0xaa1c03e3,
   0x94000268, 0x910503e0, 0x910503e1, 0x910583e2, 0xaa1c03e3, 0x94000187,
   0x910583e0, 0x910383e1, 0x910403e2, 0xaa1c03e3, 0x9400025e, 0x910503e0,
   0x910503e1, 0x910583e2, 0xaa1c03e3, 0x94000271, 0x910583e0, 0x910003e1,
   0x910103e2, 0xaa1c03e3, 0x94000254, 0x910603e0, 0x910183e1, 0x910283e2,
   0xaa1c03e3, 0x9400024f, 0x910583e0, 0x910583e1, 0x910603e2, 0xaa1c03e3,
   0x9400016e, 0x910603e0, 0x910303e1, 0x910403e2, 0xaa1c03e3, 0x94000245,
   0x910603e0, 0x910583e1, 0x910603e2, 0xaa1c03e3, 0x94000258, 0x910583e0,
   0x910303e1, 0x910303e2, 0xaa1c03e3, 0x9400023b, 0x910303e0, 0x910583e1,
   0x910303e2, 0xaa1c03e3, 0x94000236, 0x910403e0, 0xaa1b03e1, 0x910403e2,
   0xaa1c03e3, 0x94000155, 0x910683e0, 0x910383e1, 0x910403e2, 0xaa1c03e3,
   0x9400022c, 0x910383e0, 0x910383e1, 0x910403e2, 0xaa1c03e3, 0x9400023f,
   0x910603e0, 0xaa1b03e1, 0x910603e2, 0xaa1c03e3, 0x94000146, 0x910583e0,
   0x910503e1, 0x910603e2, 0xaa1c03e3, 0x94000141, 0x910403e0, 0x910483e1,
   0x910383e2, 0xaa1c03e3, 0x9400013c, 0x910583e0, 0x910403e1, 0x910583e2,
   0xaa1c03e3, 0x9400022b, 0x910603e0, 0x910603e1, 0x910303e2, 0xaa1c03e3,
   0x94000132, 0x910383e0, 0x910383e1, 0x910683e2, 0xaa1c03e3, 0x9400012d,
   0x910603e0, 0x910383e1, 0x910603e2, 0xaa1c03e3, 0x94000204, 0x910303e0,
   0x910303e1, 0x910483e2, 0xaa1c03e3, 0x94000123, 0x910683e0, 0x910683e1,
   0x910503e2, 0xaa1c03e3, 0x9400011e, 0x910683e0, 0x910683e1, 0x910303e2,
   0xaa1c03e3, 0x940001f5, 0x910583ed, 0x9100026e, 0xa94029a9, 0xa94131ab,
   0xa90029c9, 0xa90131cb, 0x910603ed, 0x9100826e, 0xa94029a9, 0xa94131ab,
   0xa90029c9, 0xa90131cb, 0x910683ed, 0x9101026e, 0xa94029a9, 0xa94131ab,
   0xa90029c9, 0xa90131cb, 0x910703ff, 0xa94573fb, 0xa9446bf9, 0xa94363f7,
   0xa9425bf5, 0xa94153f3, 0xa8c67bfd, 0xd65f03c0]

def instructions : List (Array UInt8) :=
  words.map fun word => (List.range 4).toArray.map fun i => UInt8.ofNat (word.toNat >>> (8 * i))

def program := routineImage instructions

def sites : List (Stage × Nat) :=
  stages.zipIdx.map fun (stage, i) => (stage, 204 + 20 * i)

theorem entry_checked : checkStraightLine program 0 entry = true := by decide +kernel

theorem sites_checked :
    sites.all (fun (stage, offset) =>
      checkStraightLine program (offset - 16) (arguments stage) &&
      decide (decodeAt program offset = some (call stage offset))) = true := by decide +kernel

theorem exit_checked : checkStraightLine program 848 exit = true := by decide +kernel

end Discv5.Imported.Secp256k1PointAdd.ARM64
