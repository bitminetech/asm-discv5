import Proofs.ARM64.LinkedExecution
import Proofs.Poly1305.ARM64Replay

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (Instr)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt routineImage)

abbrev Word := BitVec 64

def modulusOffset : Nat := 0xf28
def sevenOffset : Nat := 0x1058
def exponentOffset : Nat := 0x1098
def mulOffset : Nat := 0xb00
def powOffset : Nat := 0xa20
def addOffset : Nat := 0xe70
def subOffset : Nat := 0xed0

def words : List (BitVec 32) :=
  [0xa9ba7bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90363f7, 0xa9046bf9,
   0xa90573fb, 0xd10303ff, 0xaa0003f3, 0xaa0103f4, 0x1000781c, 0xd28000a0,
   0x39400295, 0x51000aa9, 0x7100053f, 0x54000c08, 0x9100068f, 0xa9402dec,
   0xa94125ea, 0xdac00d29, 0xdac00d4a, 0xdac00d6b, 0xdac00d8c, 0xa9403b8d,
   0xa941438f, 0xeb0d013f, 0xfa0e015f, 0xfa0f017f, 0xfa10019f, 0x54000a42,
   0x910003ef, 0xa90029e9, 0xa90131eb, 0xaa1303e0, 0x910003e1, 0x91012382,
   0xaa1c03e3, 0x9400029b, 0x910083e0, 0xaa1303e1, 0xaa1303e2, 0xaa1c03e3,
   0x94000296, 0x910083e0, 0x910083e1, 0xaa1303e2, 0xaa1c03e3, 0x94000291,
   0x910083e0, 0x910083e1, 0x10007c82, 0xaa1c03e3, 0x94000368, 0x910103e0,
   0x910083e1, 0x10007de2, 0xaa1c03e3, 0x9400024f, 0x910183e0, 0x910103e1,
   0x910103e2, 0xaa1c03e3, 0x94000282, 0x910183ef, 0xa94029e9, 0xa94131eb,
   0x910083ef, 0xa94039ed, 0xa94141ef, 0xca0d0129, 0xca0e014a, 0xca0f016b,
   0xca10018c, 0xaa0a0129, 0xaa0c016b, 0xaa0b0129, 0xd28000a0, 0xb5000449,
   0x910203ed, 0xd2800029, 0xa9007da9, 0xa9017dbf, 0x910183e0, 0x910103e1,
   0x910203e2, 0xaa1c03e3, 0x9400026a, 0xf94033e9, 0xca150129, 0x36000129,
   0x910283ed, 0xa9007dbf, 0xa9017dbf, 0x910103e0, 0x910283e1, 0x910103e2,
   0xaa1c03e3, 0x94000353, 0x910103ed, 0x9100826e, 0xa94029a9, 0xa94131ab,
   0xa90029c9, 0xa90131cb, 0x9100a38d, 0x9101026e, 0xa94029a9, 0xa94131ab,
   0xa90029c9, 0xa90131cb, 0xd2800000, 0x910303ff, 0xa94573fb, 0xa9446bf9,
   0xa94363f7, 0xa9425bf5, 0xa94153f3, 0xa8c67bfd, 0xd65f03c0]

def instructions : List (Array UInt8) :=
  words.map fun word => (List.range 4).toArray.map fun i => UInt8.ofNat (word.toNat >>> (8 * i))

def image : Word → Arm64.Program := routineImage instructions

/-- Byte offsets in the modeled function, including the final return. -/
theorem codeExtent : words.length * 4 = 0x1dc := by decide +kernel

/-- Each modeled instruction is accepted by the pinned decoder. -/
theorem decoded_all :
    ((List.range words.length).map fun i => (decodeAt image (4 * i)).isSome).all id = true := by
  decide +kernel

inductive Child where
  | mul
  | add
  | pow
  | sub
  deriving DecidableEq

def Child.offset : Child → Nat
  | .mul => mulOffset
  | .add => addOffset
  | .pow => powOffset
  | .sub => subOffset

inductive Call where
  | encodeX
  | squareX
  | cubeX
  | addSeven
  | squareRoot
  | squareY
  | decodeY
  | negateY

def Call.child : Call → Child
  | .encodeX | .squareX | .cubeX | .squareY | .decodeY => .mul
  | .addSeven => .add
  | .squareRoot => .pow
  | .negateY => .sub

def Call.offset : Call → Nat
  | .encodeX => 0x94
  | .squareX => 0xa8
  | .cubeX => 0xbc
  | .addSeven => 0xd0
  | .squareRoot => 0xe4
  | .squareY => 0xf8
  | .decodeY => 0x158
  | .negateY => 0x184

def Call.op (site : Call) : Instr :=
  .bl (BitVec.ofNat 64 (site.child.offset - site.offset))

theorem Call.decoded (site : Call) : decodeAt image site.offset = some site.op := by
  cases site <;> decide +kernel

inductive Block where
  | tag
  | coordinate
  | encode
  | square
  | cube
  | addSeven
  | exponentiate
  | verify
  | checkRoot
  | decodeRoot
  | testParity
  | negate
  | publish
  | leave

def Block.extent : Block → Nat × Nat
  | .tag => (0, 0x40)
  | .coordinate => (0x40, 0x78)
  | .encode => (0x78, 0x94)
  | .square => (0x98, 0xa8)
  | .cube => (0xac, 0xbc)
  | .addSeven => (0xc0, 0xd0)
  | .exponentiate => (0xd4, 0xe4)
  | .verify => (0xe8, 0xf8)
  | .checkRoot => (0xfc, 0x138)
  | .decodeRoot => (0x138, 0x158)
  | .testParity => (0x15c, 0x164)
  | .negate => (0x168, 0x184)
  | .publish => (0x188, 0x1bc)
  | .leave => (0x1bc, 0x1dc)

def Block.ops (block : Block) : List Instr :=
  (((words.drop (block.extent.1 / 4)).take ((block.extent.2 - block.extent.1) / 4)).filterMap
    Arm64.decode)

set_option maxHeartbeats 4000000 in
theorem Block.checked (block : Block) :
    checkStraightLine image block.extent.1 block.ops = true := by
  cases block <;> decide +kernel

theorem Block.full (block : Block) : block.ops.length * 4 = block.extent.2 - block.extent.1 := by
  cases block <;> decide +kernel

theorem parity_decoded :
    decodeAt image 0x164 = some (.tbz .W32 false .x9 0 0x24#64) := by decide +kernel

end Discv5.Imported.Secp256k1LiftX.ARM64
