import LeanRV64D.InstsEnd
import LeanRV64D.Fetch
import Models.Discv5ENRTextDecodeStrictRISCV64Image

noncomputable section

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := SequentialState RegisterType trivialChoiceSource

inductive Encoding where
  | compressed (word : BitVec 16)
  | base (word : BitVec 32)
  deriving DecidableEq

def Encoding.width : Encoding → Nat
  | .compressed _ => 2
  | .base _ => 4

private def wordBytes {w : Nat} (word : BitVec w) (size : Nat) : List (BitVec 8) :=
  (List.range size).map (fun i => (word >>> (8 * i)).setWidth 8)

def Encoding.bytes : Encoding → List (BitVec 8)
  | .compressed word => wordBytes word 2
  | .base word => wordBytes word 4

def Encoding.decode : Encoding → SailM instruction
  | .compressed word => encdec_compressed_backwards word
  | .base word => encdec_backwards word

/-- Read the next little-endian instruction encoding from the mapped byte extent.
Sail's width classifier selects compressed or 32-bit decoding. -/
def encodingAt (bytes : List (BitVec 8)) (offset : Nat) : Option Encoding := do
  let lo := (← bytes[offset + 1]?) ++ (← bytes[offset]?)
  if isRVC lo then
    return .compressed lo
  else
    return .base ((← bytes[offset + 3]?) ++ (← bytes[offset + 2]?) ++ lo)

def decodeAt (bytes : List (BitVec 8)) (offset : Nat) (m : Machine) :
    Option (Nat × EStateM.Result (Sail.Error exception) Machine instruction) :=
  (encodingAt bytes offset).map (fun i => (i.width, i.decode.run m))

structure Site where
  offset : Nat
  encoding : Encoding
  instr : instruction
  scalar : instruction

private abbrev r : BitVec 5 → regidx := .Regidx

/-- Exact linked instruction encodings, including the resolved loop branch displacements. -/
def sites : List Site :=
  [⟨0, .compressed 0x7159, .C_ADDI16SP ((-7)), .ITYPE ((-112), r 2, r 2, .ADDI)⟩,
   ⟨2, .compressed 0xe006, .C_SDSP (0, r 1), .STORE (0, r 1, r 2, 8)⟩,
   ⟨4, .compressed 0xe422, .C_SDSP (1, r 8), .STORE (8, r 8, r 2, 8)⟩,
   ⟨6, .compressed 0xe826, .C_SDSP (2, r 9), .STORE (16, r 9, r 2, 8)⟩,
   ⟨8, .compressed 0xec4a, .C_SDSP (3, r 18), .STORE (24, r 18, r 2, 8)⟩,
   ⟨10, .compressed 0xf04e, .C_SDSP (4, r 19), .STORE (32, r 19, r 2, 8)⟩,
   ⟨12, .compressed 0xf452, .C_SDSP (5, r 20), .STORE (40, r 20, r 2, 8)⟩,
   ⟨14, .compressed 0xf856, .C_SDSP (6, r 21), .STORE (48, r 21, r 2, 8)⟩,
   ⟨16, .compressed 0xfc5a, .C_SDSP (7, r 22), .STORE (56, r 22, r 2, 8)⟩,
   ⟨18, .compressed 0xe0de, .C_SDSP (8, r 23), .STORE (64, r 23, r 2, 8)⟩,
   ⟨20, .compressed 0xe4e2, .C_SDSP (9, r 24), .STORE (72, r 24, r 2, 8)⟩,
   ⟨22, .compressed 0xe8e6, .C_SDSP (10, r 25), .STORE (80, r 25, r 2, 8)⟩,
   ⟨24, .compressed 0xecea, .C_SDSP (11, r 26), .STORE (88, r 26, r 2, 8)⟩,
   ⟨26, .compressed 0xf0ee, .C_SDSP (12, r 27), .STORE (96, r 27, r 2, 8)⟩,
   ⟨28, .compressed 0x892e, .C_MV (r 18, r 11), .RTYPE (r 11, r 0, r 18, .ADD)⟩,
   ⟨30, .compressed 0x82aa, .C_MV (r 5, r 10), .RTYPE (r 10, r 0, r 5, .ADD)⟩,
   ⟨32, .compressed 0x4515, .C_LI (5, r 10), .ITYPE (5, r 0, r 10, .ADDI)⟩,
   ⟨34, .base 0x0102b983, .LOAD (16, r 5, r 19, false, 8), .LOAD (16, r 5, r 19, false, 8)⟩,
   ⟨38, .compressed 0x4891, .C_LI (4, r 17), .ITYPE (4, r 0, r 17, .ADDI)⟩,
   ⟨40, .base 0x1119ef63, .BTYPE (286, r 17, r 19, .BLTU), .BTYPE (286, r 17, r 19, .BLTU)⟩,
   ⟨44, .base 0x0082b483, .LOAD (8, r 5, r 9, false, 8), .LOAD (8, r 5, r 9, false, 8)⟩,
   ⟨48, .compressed 0x9496, .C_ADD (r 9, r 5), .RTYPE (r 5, r 9, r 9, .ADD)⟩,
   ⟨50, .base 0x0004c303, .LOAD (0, r 9, r 6, true, 1), .LOAD (0, r 9, r 6, true, 1)⟩,
   ⟨54, .base 0x06500893, .ITYPE (101, r 0, r 17, .ADDI), .ITYPE (101, r 0, r 17, .ADDI)⟩,
   ⟨58, .base 0x11131663, .BTYPE (268, r 17, r 6, .BNE), .BTYPE (268, r 17, r 6, .BNE)⟩,
   ⟨62, .base 0x0014c303, .LOAD (1, r 9, r 6, true, 1), .LOAD (1, r 9, r 6, true, 1)⟩,
   ⟨66, .base 0x06e00893, .ITYPE (110, r 0, r 17, .ADDI), .ITYPE (110, r 0, r 17, .ADDI)⟩,
   ⟨70, .base 0x11131063, .BTYPE (256, r 17, r 6, .BNE), .BTYPE (256, r 17, r 6, .BNE)⟩,
   ⟨74, .base 0x0024c303, .LOAD (2, r 9, r 6, true, 1), .LOAD (2, r 9, r 6, true, 1)⟩,
   ⟨78, .base 0x07200893, .ITYPE (114, r 0, r 17, .ADDI), .ITYPE (114, r 0, r 17, .ADDI)⟩,
   ⟨82, .base 0x0f131a63, .BTYPE (244, r 17, r 6, .BNE), .BTYPE (244, r 17, r 6, .BNE)⟩,
   ⟨86, .base 0x0034c303, .LOAD (3, r 9, r 6, true, 1), .LOAD (3, r 9, r 6, true, 1)⟩,
   ⟨90, .base 0x03a00893, .ITYPE (58, r 0, r 17, .ADDI), .ITYPE (58, r 0, r 17, .ADDI)⟩,
   ⟨94, .base 0x0f131463, .BTYPE (232, r 17, r 6, .BNE), .BTYPE (232, r 17, r 6, .BNE)⟩,
   ⟨98, .compressed 0x0491, .C_ADDI (4, r 9), .ITYPE (4, r 9, r 9, .ADDI)⟩,
   ⟨100, .compressed 0x19f1, .C_ADDI ((-4), r 19), .ITYPE ((-4), r 19, r 19, .ADDI)⟩,
   ⟨102, .base 0x0039f293, .ITYPE (3, r 19, r 5, .ANDI), .ITYPE (3, r 19, r 5, .ANDI)⟩,
   ⟨106, .compressed 0x4885, .C_LI (1, r 17), .ITYPE (1, r 0, r 17, .ADDI)⟩,
   ⟨108, .base 0x0d128d63, .BTYPE (218, r 17, r 5, .BEQ), .BTYPE (218, r 17, r 5, .BEQ)⟩,
   ⟨112, .compressed 0x4301, .C_LI (0, r 6), .ITYPE (0, r 0, r 6, .ADDI)⟩,
   ⟨114, .base 0x03337e63, .BTYPE (60, r 19, r 6, .BGEU), .BTYPE (60, r 19, r 6, .BGEU)⟩,
   ⟨118, .base 0x006483b3, .RTYPE (r 6, r 9, r 7, .ADD), .RTYPE (r 6, r 9, r 7, .ADD)⟩,
   ⟨122, .base 0x0003c383, .LOAD (0, r 7, r 7, true, 1), .LOAD (0, r 7, r 7, true, 1)⟩,
   ⟨126, .compressed 0x0305, .C_ADDI (1, r 6), .ITYPE (1, r 6, r 6, .ADDI)⟩,
   ⟨128, .compressed 0x4ee9, .C_LI (26, r 29), .ITYPE (26, r 0, r 29, .ADDI)⟩,
   ⟨130, .base 0xfbf38e13, .ITYPE ((-65), r 7, r 28, .ADDI), .ITYPE ((-65), r 7, r 28, .ADDI)⟩,
   ⟨134, .base 0xffde66e3, .BTYPE ((-20), r 29, r 28, .BLTU), .BTYPE ((-20), r 29, r 28, .BLTU)⟩,
   ⟨138, .base 0xf9f38e13, .ITYPE ((-97), r 7, r 28, .ADDI), .ITYPE ((-97), r 7, r 28, .ADDI)⟩,
   ⟨142, .base 0xffde62e3, .BTYPE ((-28), r 29, r 28, .BLTU), .BTYPE ((-28), r 29, r 28, .BLTU)⟩,
   ⟨146, .compressed 0x4ea9, .C_LI (10, r 29), .ITYPE (10, r 0, r 29, .ADDI)⟩,
   ⟨148, .base 0xfd038e13, .ITYPE ((-48), r 7, r 28, .ADDI), .ITYPE ((-48), r 7, r 28, .ADDI)⟩,
   ⟨152, .base 0xfdde6de3, .BTYPE ((-38), r 29, r 28, .BLTU), .BTYPE ((-38), r 29, r 28, .BLTU)⟩,
   ⟨156, .base 0x02d00893, .ITYPE (45, r 0, r 17, .ADDI), .ITYPE (45, r 0, r 17, .ADDI)⟩,
   ⟨160, .base 0xfd1389e3, .BTYPE ((-46), r 17, r 7, .BEQ), .BTYPE ((-46), r 17, r 7, .BEQ)⟩,
   ⟨164, .base 0x05f00893, .ITYPE (95, r 0, r 17, .ADDI), .ITYPE (95, r 0, r 17, .ADDI)⟩,
   ⟨168, .base 0xfd1385e3, .BTYPE ((-54), r 17, r 7, .BEQ), .BTYPE ((-54), r 17, r 7, .BEQ)⟩,
   ⟨172, .compressed 0xa869, .C_J (77), .JAL (154, r 0)⟩,
   ⟨174, .compressed 0xa85d, .C_J 91, .JAL (182, r 0)⟩,
   ⟨176, .base 0x00300293, .ITYPE (3, r 0, r 5, .ADDI), .ITYPE (3, r 0, r 5, .ADDI)⟩,
   ⟨180, .base 0x0022d293, .SHIFTIOP (2, r 5, r 5, .SRLI), .SHIFTIOP (2, r 5, r 5, .SRLI)⟩,
   ⟨184, .compressed 0x4505, .C_LI (1, r 10), .ITYPE (1, r 0, r 10, .ADDI)⟩,
   ⟨186, .base 0x00093303, .LOAD (0, r 18, r 6, false, 8), .LOAD (0, r 18, r 6, false, 8)⟩,
   ⟨190, .compressed 0x48e1, .C_LI (24, r 17), .ITYPE (24, r 0, r 17, .ADDI)⟩,
   ⟨192, .base 0x09136363, .BTYPE (134, r 17, r 6, .BLTU), .BTYPE (134, r 17, r 6, .BLTU)⟩,
   ⟨196, .compressed 0x1321, .C_ADDI ((-24), r 6), .ITYPE ((-24), r 6, r 6, .ADDI)⟩,
   ⟨198, .base 0x08536063, .BTYPE (128, r 5, r 6, .BLTU), .BTYPE (128, r 5, r 6, .BLTU)⟩,
   ⟨202, .compressed 0x4515, .C_LI (5, r 10), .ITYPE (5, r 0, r 10, .ADDI)⟩,
   ⟨204, .base 0x01890a13, .ITYPE (24, r 18, r 20, .ADDI), .ITYPE (24, r 18, r 20, .ADDI)⟩,
   ⟨208, .compressed 0x4a81, .C_LI (0, r 21), .ITYPE (0, r 0, r 21, .ADDI)⟩,
   ⟨210, .compressed 0x4b01, .C_LI (0, r 22), .ITYPE (0, r 0, r 22, .ADDI)⟩,
   ⟨212, .base 0x04098f63, .BTYPE (94, r 0, r 19, .BEQ), .BTYPE (94, r 0, r 19, .BEQ)⟩,
   ⟨216, .base 0x0004c303, .LOAD (0, r 9, r 6, true, 1), .LOAD (0, r 9, r 6, true, 1)⟩,
   ⟨220, .compressed 0x0485, .C_ADDI (1, r 9), .ITYPE (1, r 9, r 9, .ADDI)⟩,
   ⟨222, .compressed 0x19fd, .C_ADDI ((-1), r 19), .ITYPE ((-1), r 19, r 19, .ADDI)⟩,
   ⟨224, .compressed 0x4e69, .C_LI (26, r 28), .ITYPE (26, r 0, r 28, .ADDI)⟩,
   ⟨226, .base 0xfbf30393, .ITYPE ((-65), r 6, r 7, .ADDI), .ITYPE ((-65), r 6, r 7, .ADDI)⟩,
   ⟨230, .base 0x03c3e863, .BTYPE (48, r 28, r 7, .BLTU), .BTYPE (48, r 28, r 7, .BLTU)⟩,
   ⟨234, .base 0xf9f30393, .ITYPE ((-97), r 6, r 7, .ADDI), .ITYPE ((-97), r 6, r 7, .ADDI)⟩,
   ⟨238, .base 0x03c3e063, .BTYPE (32, r 28, r 7, .BLTU), .BTYPE (32, r 28, r 7, .BLTU)⟩,
   ⟨242, .compressed 0x4e29, .C_LI (10, r 28), .ITYPE (10, r 0, r 28, .ADDI)⟩,
   ⟨244, .base 0xfd030393, .ITYPE ((-48), r 6, r 7, .ADDI), .ITYPE ((-48), r 6, r 7, .ADDI)⟩,
   ⟨248, .base 0x01c3ed63, .BTYPE (26, r 28, r 7, .BLTU), .BTYPE (26, r 28, r 7, .BLTU)⟩,
   ⟨252, .base 0x03e00393, .ITYPE (62, r 0, r 7, .ADDI), .ITYPE (62, r 0, r 7, .ADDI)⟩,
   ⟨256, .base 0x02d00893, .ITYPE (45, r 0, r 17, .ADDI), .ITYPE (45, r 0, r 17, .ADDI)⟩,
   ⟨260, .base 0x01130963, .BTYPE (18, r 17, r 6, .BEQ), .BTYPE (18, r 17, r 6, .BEQ)⟩,
   ⟨264, .base 0x03f00393, .ITYPE (63, r 0, r 7, .ADDI), .ITYPE (63, r 0, r 7, .ADDI)⟩,
   ⟨268, .compressed 0xa029, .C_J (5), .JAL (10, r 0)⟩,
   ⟨270, .compressed 0x03e9, .C_ADDI (26, r 7), .ITYPE (26, r 7, r 7, .ADDI)⟩,
   ⟨272, .compressed 0xa019, .C_J (3), .JAL (6, r 0)⟩,
   ⟨274, .base 0x03438393, .ITYPE (52, r 7, r 7, .ADDI), .ITYPE (52, r 7, r 7, .ADDI)⟩,
   ⟨278, .compressed 0x0a9a, .C_SLLI (6, r 21), .SHIFTIOP (6, r 21, r 21, .SLLI)⟩,
   ⟨280, .base 0x007aeab3, .RTYPE (r 7, r 21, r 21, .OR), .RTYPE (r 7, r 21, r 21, .OR)⟩,
   ⟨284, .compressed 0x0b19, .C_ADDI (6, r 22), .ITYPE (6, r 22, r 22, .ADDI)⟩,
   ⟨286, .compressed 0x48a1, .C_LI (8, r 17), .ITYPE (8, r 0, r 17, .ADDI)⟩,
   ⟨288, .base 0xfb1b6ae3, .BTYPE ((-76), r 17, r 22, .BLTU), .BTYPE ((-76), r 17, r 22, .BLTU)⟩,
   ⟨292, .compressed 0x1b61, .C_ADDI ((-8), r 22), .ITYPE ((-8), r 22, r 22, .ADDI)⟩,
   ⟨294, .base 0x016ad333, .RTYPE (r 22, r 21, r 6, .SRL), .RTYPE (r 22, r 21, r 6, .SRL)⟩,
   ⟨298, .base 0x006a0023, .STORE (0, r 6, r 20, 1), .STORE (0, r 6, r 20, 1)⟩,
   ⟨302, .compressed 0x0a05, .C_ADDI (1, r 20), .ITYPE (1, r 20, r 20, .ADDI)⟩,
   ⟨304, .compressed 0xb755, .C_J ((-46)), .JAL ((-92), r 0)⟩,
   ⟨306, .compressed 0x42e1, .C_LI (24, r 5), .ITYPE (24, r 0, r 5, .ADDI)⟩,
   ⟨308, .base 0x00593423, .STORE (8, r 5, r 18, 8), .STORE (8, r 5, r 18, 8)⟩,
   ⟨312, .base 0x01890293, .ITYPE (24, r 18, r 5, .ADDI), .ITYPE (24, r 18, r 5, .ADDI)⟩,
   ⟨316, .base 0x405a02b3, .RTYPE (r 5, r 20, r 5, .SUB), .RTYPE (r 5, r 20, r 5, .SUB)⟩,
   ⟨320, .base 0x00593823, .STORE (16, r 5, r 18, 8), .STORE (16, r 5, r 18, 8)⟩,
   ⟨324, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨326, .compressed 0x6082, .C_LDSP (0, r 1), .LOAD (0, r 2, r 1, false, 8)⟩,
   ⟨328, .compressed 0x6422, .C_LDSP (1, r 8), .LOAD (8, r 2, r 8, false, 8)⟩,
   ⟨330, .compressed 0x64c2, .C_LDSP (2, r 9), .LOAD (16, r 2, r 9, false, 8)⟩,
   ⟨332, .compressed 0x6962, .C_LDSP (3, r 18), .LOAD (24, r 2, r 18, false, 8)⟩,
   ⟨334, .compressed 0x7982, .C_LDSP (4, r 19), .LOAD (32, r 2, r 19, false, 8)⟩,
   ⟨336, .compressed 0x7a22, .C_LDSP (5, r 20), .LOAD (40, r 2, r 20, false, 8)⟩,
   ⟨338, .compressed 0x7ac2, .C_LDSP (6, r 21), .LOAD (48, r 2, r 21, false, 8)⟩,
   ⟨340, .compressed 0x7b62, .C_LDSP (7, r 22), .LOAD (56, r 2, r 22, false, 8)⟩,
   ⟨342, .compressed 0x6b86, .C_LDSP (8, r 23), .LOAD (64, r 2, r 23, false, 8)⟩,
   ⟨344, .compressed 0x6c26, .C_LDSP (9, r 24), .LOAD (72, r 2, r 24, false, 8)⟩,
   ⟨346, .compressed 0x6cc6, .C_LDSP (10, r 25), .LOAD (80, r 2, r 25, false, 8)⟩,
   ⟨348, .compressed 0x6d66, .C_LDSP (11, r 26), .LOAD (88, r 2, r 26, false, 8)⟩,
   ⟨350, .compressed 0x7d86, .C_LDSP (12, r 27), .LOAD (96, r 2, r 27, false, 8)⟩,
   ⟨352, .compressed 0x6165, .C_ADDI16SP (7), .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨354, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩,
   ⟨356, .base 0x0029f293, .ITYPE (2, r 19, r 5, .ANDI), .ITYPE (2, r 19, r 5, .ANDI)⟩,
   ⟨360, .base 0x04028463, .BTYPE (72, r 0, r 5, .BEQ), .BTYPE (72, r 0, r 5, .BEQ)⟩,
   ⟨364, .base 0x013483b3, .RTYPE (r 19, r 9, r 7, .ADD), .RTYPE (r 19, r 9, r 7, .ADD)⟩,
   ⟨368, .base 0xfff3c383, .LOAD (-1, r 7, r 7, true, 1), .LOAD (-1, r 7, r 7, true, 1)⟩,
   ⟨372, .base 0xfbf38e13, .ITYPE (-65, r 7, r 28, .ADDI), .ITYPE (-65, r 7, r 28, .ADDI)⟩,
   ⟨376, .compressed 0x4ee9, .C_LI (26, r 29), .ITYPE (26, r 0, r 29, .ADDI)⟩,
   ⟨378, .base 0x01de6e63, .BTYPE (28, r 29, r 28, .BLTU), .BTYPE (28, r 29, r 28, .BLTU)⟩,
   ⟨382, .base 0xfb938e13, .ITYPE (-71, r 7, r 28, .ADDI), .ITYPE (-71, r 7, r 28, .ADDI)⟩,
   ⟨386, .base 0x06100e93, .ITYPE (97, r 0, r 29, .ADDI), .ITYPE (97, r 0, r 29, .ADDI)⟩,
   ⟨390, .base 0x01d3f863, .BTYPE (16, r 29, r 7, .BGEU), .BTYPE (16, r 29, r 7, .BGEU)⟩,
   ⟨394, .base 0x00438e13, .ITYPE (4, r 7, r 28, .ADDI), .ITYPE (4, r 7, r 28, .ADDI)⟩,
   ⟨398, .base 0x03900e93, .ITYPE (57, r 0, r 29, .ADDI), .ITYPE (57, r 0, r 29, .ADDI)⟩,
   ⟨402, .base 0xfa7eeae3, .BTYPE (-76, r 7, r 29, .BLTU), .BTYPE (-76, r 7, r 29, .BLTU)⟩,
   ⟨406, .base 0x0019f293, .ITYPE (1, r 19, r 5, .ANDI), .ITYPE (1, r 19, r 5, .ANDI)⟩,
   ⟨410, .base 0x00029763, .BTYPE (14, r 0, r 5, .BNE), .BTYPE (14, r 0, r 5, .BNE)⟩,
   ⟨414, .base 0x00fe7e13, .ITYPE (15, r 28, r 28, .ANDI), .ITYPE (15, r 28, r 28, .ANDI)⟩,
   ⟨418, .base 0xfa0e12e3, .BTYPE (-92, r 0, r 28, .BNE), .BTYPE (-92, r 0, r 28, .BNE)⟩,
   ⟨422, .compressed 0xa029, .C_J 5, .JAL (10, r 0)⟩,
   ⟨424, .base 0x003e7e13, .ITYPE (3, r 28, r 28, .ANDI), .ITYPE (3, r 28, r 28, .ANDI)⟩,
   ⟨428, .base 0xf80e1de3, .BTYPE (-102, r 0, r 28, .BNE), .BTYPE (-102, r 0, r 28, .BNE)⟩,
   ⟨432, .compressed 0x428d, .C_LI (3, r 5), .ITYPE (3, r 0, r 5, .ADDI)⟩,
   ⟨434, .base 0x025982b3, .MUL (r 5, r 19, r 5, ⟨.Low,.Signed,.Signed⟩), .MUL (r 5, r 19, r 5, ⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨438, .compressed 0xbdfd, .C_J (-129), .JAL (-258, r 0)⟩]

def expand : instruction → Option ExecutionResult
  | .C_ADD (dst, src) => some (execute_C_ADD dst src)
  | .C_ADDI (imm, dst) => some (execute_C_ADDI imm dst)
  | .C_ADDI16SP imm => some (execute_C_ADDI16SP imm)
  | .C_J imm => some (execute_C_J imm)
  | .C_JR src => some (execute_C_JR src)
  | .C_LDSP (imm, dst) => some (execute_C_LDSP imm dst)
  | .C_LI (imm, dst) => some (execute_C_LI imm dst)
  | .C_MV (dst, src) => some (execute_C_MV dst src)
  | .C_SDSP (imm, src) => some (execute_C_SDSP imm src)
  | .C_SLLI (amt, dst) => some (execute_C_SLLI amt dst)
  | _ => none

end Discv5.ENRTextDecode.RISCV64
