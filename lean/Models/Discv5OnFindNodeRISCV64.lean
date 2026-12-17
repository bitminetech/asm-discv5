import Models.Discv5OnFindNodeImage
import Models.Discv5NodeFindRISCV64

namespace Discv5.OnFindNode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.LogDistance.RISCV64 (Encoding Site)
open Discv5.Bucket.RISCV64 (storeSite loadSite)

private abbrev r : BitVec 5 → regidx := .Regidx

private abbrev c : BitVec 3 → cregidx := .Cregidx

def lowProduct : mul_op := ⟨.Low, .Signed, .Signed⟩

def linkedBytes : List (BitVec 8) := Image.riscv64.map UInt8.toBitVec

def sites : List Site :=
  [⟨0, .compressed 0x7159, .C_ADDI16SP (-7), .ITYPE (-112, r 2, r 2, .ADDI)⟩,
   storeSite 2 0xe006 0 (r 1),
   storeSite 4 0xe422 1 (r 8),
   storeSite 6 0xe826 2 (r 9),
   storeSite 8 0xec4a 3 (r 18),
   storeSite 10 0xf04e 4 (r 19),
   storeSite 12 0xf452 5 (r 20),
   storeSite 14 0xf856 6 (r 21),
   storeSite 16 0xfc5a 7 (r 22),
   storeSite 18 0xe0de 8 (r 23),
   storeSite 20 0xe4e2 9 (r 24),
   storeSite 22 0xe8e6 10 (r 25),
   storeSite 24 0xecea 11 (r 26),
   storeSite 26 0xf0ee 12 (r 27),
   ⟨28, .compressed 0x8d2a, .C_MV (r 26, r 10), .RTYPE (r 10, r 0, r 26, .ADD)⟩,
   ⟨30, .compressed 0x4585, .C_LI (1, r 11), .ITYPE (1, r 0, r 11, .ADDI)⟩,
   ⟨32, .base 0x9f1ff0ef, .JAL (-1552, r 1), .JAL (-1552, r 1)⟩,
   ⟨36, .base 0x14050163, .BTYPE (322, r 0, r 10, .BEQ), .BTYPE (322, r 0, r 10, .BEQ)⟩,
   ⟨40, .compressed 0x84aa, .C_MV (r 9, r 10), .RTYPE (r 10, r 0, r 9, .ADD)⟩,
   ⟨42, .base 0x0004b283, .LOAD (0, r 9, r 5, false, 8), .LOAD (0, r 9, r 5, false, 8)⟩,
   ⟨46, .compressed 0x4889, .C_LI (2, r 17), .ITYPE (2, r 0, r 17, .ADDI)⟩,
   ⟨48, .base 0x13129b63, .BTYPE (310, r 17, r 5, .BNE), .BTYPE (310, r 17, r 5, .BNE)⟩,
   ⟨52, .compressed 0x6899, .C_LUI (6, r 17), .UTYPE (6, r 17, .LUI)⟩,
   ⟨54, .base 0xce088893, .ITYPE ((-800), r 17, r 17, .ADDI), .ITYPE ((-800), r 17, r 17, .ADDI)⟩,
   ⟨58, .base 0x011d0cb3, .RTYPE (r 17, r 26, r 25, .ADD), .RTYPE (r 17, r 26, r 25, .ADD)⟩,
   ⟨62, .base 0x008cb283, .LOAD (8, r 25, r 5, false, 8), .LOAD (8, r 25, r 5, false, 8)⟩,
   ⟨66, .compressed 0x9c96, .C_ADD (r 25, r 5), .RTYPE (r 5, r 25, r 25, .ADD)⟩,
   ⟨68, .base 0x41948933, .RTYPE (r 25, r 9, r 18, .SUB), .RTYPE (r 25, r 9, r 18, .SUB)⟩,
   ⟨72, .base 0x00595913, .SHIFTIOP (5, r 18, r 18, .SRLI), .SHIFTIOP (5, r 18, r 18, .SRLI)⟩,
   ⟨76, .base 0x0184b983, .LOAD (24, r 9, r 19, false, 8), .LOAD (24, r 9, r 19, false, 8)⟩,
   ⟨80, .compressed 0x99ca, .C_ADD (r 19, r 18), .RTYPE (r 18, r 19, r 19, .ADD)⟩,
   ⟨82, .compressed 0x0905, .C_ADDI (1, r 18), .ITYPE (1, r 18, r 18, .ADDI)⟩,
   ⟨84, .compressed 0x4a01, .C_LI (0, r 20), .ITYPE (0, r 0, r 20, .ADDI)⟩,
   ⟨86, .base 0x05397d63, .BTYPE (90, r 19, r 18, .BGEU), .BTYPE (90, r 19, r 18, .BGEU)⟩,
   ⟨90, .base 0x00591593, .SHIFTIOP (5, r 18, r 11, .SLLI), .SHIFTIOP (5, r 18, r 11, .SLLI)⟩,
   ⟨94, .compressed 0x95e6, .C_ADD (r 11, r 25), .RTYPE (r 25, r 11, r 11, .ADD)⟩,
   ⟨96, .base 0x0185b283, .LOAD (24, r 11, r 5, false, 8), .LOAD (24, r 11, r 5, false, 8)⟩,
   ⟨100, .compressed 0x9916, .C_ADD (r 18, r 5), .RTYPE (r 5, r 18, r 18, .ADD)⟩,
   ⟨102, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨104, .base 0x9e9ff0ef, .JAL (-1560, r 1), .JAL (-1560, r 1)⟩,
   ⟨108, .base 0x0e058d63, .BTYPE (250, r 0, r 11, .BEQ), .BTYPE (250, r 0, r 11, .BEQ)⟩,
   ⟨112, .compressed 0x8b2a, .C_MV (r 22, r 10), .RTYPE (r 10, r 0, r 22, .ADD)⟩,
   ⟨114, .base 0x10000893, .ITYPE (256, r 0, r 17, .ADDI), .ITYPE (256, r 0, r 17, .ADDI)⟩,
   ⟨118, .base 0xff68e0e3, .BTYPE (-32, r 22, r 17, .BLTU), .BTYPE (-32, r 22, r 17, .BLTU)⟩,
   ⟨122, .compressed 0x48c1, .C_LI (16, r 17), .ITYPE (16, r 0, r 17, .ADDI)⟩,
   ⟨124, .base 0xfd1a7de3, .BTYPE (-38, r 17, r 20, .BGEU), .BTYPE (-38, r 17, r 20, .BGEU)⟩,
   ⟨128, .compressed 0x688d, .C_LUI (3, r 17), .UTYPE (3, r 17, .LUI)⟩,
   ⟨130, .base 0x3e088893, .ITYPE (992, r 17, r 17, .ADDI), .ITYPE (992, r 17, r 17, .ADDI)⟩,
   ⟨134, .base 0x011d0333, .RTYPE (r 17, r 26, r 6, .ADD), .RTYPE (r 17, r 26, r 6, .ADD)⟩,
   ⟨138, .compressed 0x4381, .C_LI (0, r 7), .ITYPE (0, r 0, r 7, .ADDI)⟩,
   ⟨140, .base 0x0143fb63, .BTYPE (22, r 20, r 7, .BGEU), .BTYPE (22, r 20, r 7, .BGEU)⟩,
   ⟨144, .base 0x00339e13, .SHIFTIOP (3, r 7, r 28, .SLLI), .SHIFTIOP (3, r 7, r 28, .SLLI)⟩,
   ⟨148, .compressed 0x9e1a, .C_ADD (r 28, r 6), .RTYPE (r 6, r 28, r 28, .ADD)⟩,
   ⟨150, .base 0x000e3e03, .LOAD (0, r 28, r 28, false, 8), .LOAD (0, r 28, r 28, false, 8)⟩,
   ⟨154, .base 0xfb6e0ee3, .BTYPE (-68, r 22, r 28, .BEQ), .BTYPE (-68, r 22, r 28, .BEQ)⟩,
   ⟨158, .compressed 0x0385, .C_ADDI (1, r 7), .ITYPE (1, r 7, r 7, .ADDI)⟩,
   ⟨160, .compressed 0xb7f5, .C_J (-10), .JAL (-20, r 0)⟩,
   ⟨162, .base 0x003a1e13, .SHIFTIOP (3, r 20, r 28, .SLLI), .SHIFTIOP (3, r 20, r 28, .SLLI)⟩,
   ⟨166, .compressed 0x9e1a, .C_ADD (r 28, r 6), .RTYPE (r 6, r 28, r 28, .ADD)⟩,
   ⟨168, .base 0x016e3023, .STORE (0, r 22, r 28, 8), .STORE (0, r 22, r 28, 8)⟩,
   ⟨172, .compressed 0x0a05, .C_ADDI (1, r 20), .ITYPE (1, r 20, r 20, .ADDI)⟩,
   ⟨174, .compressed 0xb765, .C_J (-44), .JAL (-88, r 0)⟩,
   ⟨176, .compressed 0x4a81, .C_LI (0, r 21), .ITYPE (0, r 0, r 21, .ADDI)⟩,
   ⟨178, .compressed 0x4c81, .C_LI (0, r 25), .ITYPE (0, r 0, r 25, .ADDI)⟩,
   ⟨180, .base 0x094cfd63, .BTYPE (154, r 20, r 25, .BGEU), .BTYPE (154, r 20, r 25, .BGEU)⟩,
   ⟨184, .compressed 0x48c1, .C_LI (16, r 17), .ITYPE (16, r 0, r 17, .ADDI)⟩,
   ⟨186, .base 0x091afa63, .BTYPE (148, r 17, r 21, .BGEU), .BTYPE (148, r 17, r 21, .BGEU)⟩,
   ⟨190, .compressed 0x688d, .C_LUI (3, r 17), .UTYPE (3, r 17, .LUI)⟩,
   ⟨192, .base 0x3e088893, .ITYPE (992, r 17, r 17, .ADDI), .ITYPE (992, r 17, r 17, .ADDI)⟩,
   ⟨196, .base 0x011d02b3, .RTYPE (r 17, r 26, r 5, .ADD), .RTYPE (r 17, r 26, r 5, .ADD)⟩,
   ⟨200, .base 0x003c9313, .SHIFTIOP (3, r 25, r 6, .SLLI), .SHIFTIOP (3, r 25, r 6, .SLLI)⟩,
   ⟨204, .compressed 0x929a, .C_ADD (r 5, r 6), .RTYPE (r 6, r 5, r 5, .ADD)⟩,
   ⟨206, .base 0x0002bb03, .LOAD (0, r 5, r 22, false, 8), .LOAD (0, r 5, r 22, false, 8)⟩,
   ⟨210, .compressed 0x0c85, .C_ADDI (1, r 25), .ITYPE (1, r 25, r 25, .ADDI)⟩,
   ⟨212, .base 0x000b1e63, .BTYPE (28, r 0, r 22, .BNE), .BTYPE (28, r 0, r 22, .BNE)⟩,
   ⟨216, .compressed 0x688d, .C_LUI (3, r 17), .UTYPE (3, r 17, .LUI)⟩,
   ⟨218, .base 0x46088893, .ITYPE (1120, r 17, r 17, .ADDI), .ITYPE (1120, r 17, r 17, .ADDI)⟩,
   ⟨222, .base 0x011d02b3, .RTYPE (r 17, r 26, r 5, .ADD), .RTYPE (r 17, r 26, r 5, .ADD)⟩,
   ⟨226, .base 0x003a9313, .SHIFTIOP (3, r 21, r 6, .SLLI), .SHIFTIOP (3, r 21, r 6, .SLLI)⟩,
   ⟨230, .compressed 0x929a, .C_ADD (r 5, r 6), .RTYPE (r 6, r 5, r 5, .ADD)⟩,
   ⟨232, .base 0x0002b023, .STORE (0, r 0, r 5, 8), .STORE (0, r 0, r 5, 8)⟩,
   ⟨236, .compressed 0x0a85, .C_ADDI (1, r 21), .ITYPE (1, r 21, r 21, .ADDI)⟩,
   ⟨238, .compressed 0xb7d9, .C_J (-29), .JAL (-58, r 0)⟩,
   ⟨240, .base 0x008d3283, .LOAD (8, r 26, r 5, false, 8), .LOAD (8, r 26, r 5, false, 8)⟩,
   ⟨244, .compressed 0x6885, .C_LUI (1, r 17), .UTYPE (1, r 17, .LUI)⟩,
   ⟨246, .base 0x83088893, .ITYPE ((-2000), r 17, r 17, .ADDI), .ITYPE ((-2000), r 17, r 17, .ADDI)⟩,
   ⟨250, .base 0x01128bb3, .RTYPE (r 17, r 5, r 23, .ADD), .RTYPE (r 17, r 5, r 23, .ADD)⟩,
   ⟨254, .base 0x1ba00c13, .ITYPE (442, r 0, r 24, .ADDI), .ITYPE (442, r 0, r 24, .ADDI)⟩,
   ⟨258, .compressed 0x48c1, .C_LI (16, r 17), .ITYPE (16, r 0, r 17, .ADDI)⟩,
   ⟨260, .base 0xfb1af8e3, .BTYPE (-80, r 17, r 21, .BGEU), .BTYPE (-80, r 17, r 21, .BGEU)⟩,
   ⟨264, .base 0x068bc283, .LOAD (104, r 23, r 5, true, 1), .LOAD (104, r 23, r 5, true, 1)⟩,
   ⟨268, .compressed 0x4885, .C_LI (1, r 17), .ITYPE (1, r 0, r 17, .ADDI)⟩,
   ⟨270, .base 0x03129a63, .BTYPE (52, r 17, r 5, .BNE), .BTYPE (52, r 17, r 5, .BNE)⟩,
   ⟨274, .base 0x06abc283, .LOAD (106, r 23, r 5, true, 1), .LOAD (106, r 23, r 5, true, 1)⟩,
   ⟨278, .base 0x02028663, .BTYPE (44, r 0, r 5, .BEQ), .BTYPE (44, r 0, r 5, .BEQ)⟩,
   ⟨282, .base 0x008d3283, .LOAD (8, r 26, r 5, false, 8), .LOAD (8, r 26, r 5, false, 8)⟩,
   ⟨286, .base 0x04828513, .ITYPE (72, r 5, r 10, .ADDI), .ITYPE (72, r 5, r 10, .ADDI)⟩,
   ⟨290, .compressed 0x85de, .C_MV (r 11, r 23), .RTYPE (r 23, r 0, r 11, .ADD)⟩,
   ⟨292, .base 0xdddfc0ef, .JAL (-12836, r 1), .JAL (-12836, r 1)⟩,
   ⟨296, .base 0x01651d63, .BTYPE (26, r 22, r 10, .BNE), .BTYPE (26, r 22, r 10, .BNE)⟩,
   ⟨300, .compressed 0x688d, .C_LUI (3, r 17), .UTYPE (3, r 17, .LUI)⟩,
   ⟨302, .base 0x46088893, .ITYPE (1120, r 17, r 17, .ADDI), .ITYPE (1120, r 17, r 17, .ADDI)⟩,
   ⟨306, .base 0x011d02b3, .RTYPE (r 17, r 26, r 5, .ADD), .RTYPE (r 17, r 26, r 5, .ADD)⟩,
   ⟨310, .base 0x003a9313, .SHIFTIOP (3, r 21, r 6, .SLLI), .SHIFTIOP (3, r 21, r 6, .SLLI)⟩,
   ⟨314, .compressed 0x929a, .C_ADD (r 5, r 6), .RTYPE (r 6, r 5, r 5, .ADD)⟩,
   ⟨316, .base 0x0172b023, .STORE (0, r 23, r 5, 8), .STORE (0, r 23, r 5, 8)⟩,
   ⟨320, .compressed 0x0a85, .C_ADDI (1, r 21), .ITYPE (1, r 21, r 21, .ADDI)⟩,
   ⟨322, .base 0x1c0b8b93, .ITYPE (448, r 23, r 23, .ADDI), .ITYPE (448, r 23, r 23, .ADDI)⟩,
   ⟨326, .compressed 0x1c7d, .C_ADDI ((-1), r 24), .ITYPE ((-1), r 24, r 24, .ADDI)⟩,
   ⟨328, .base 0xfa0c1de3, .BTYPE (-70, r 0, r 24, .BNE), .BTYPE (-70, r 0, r 24, .BNE)⟩,
   ⟨332, .compressed 0xb7a5, .C_J (-76), .JAL (-152, r 0)⟩,
   ⟨334, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨336, .compressed 0x85d6, .C_MV (r 11, r 21), .RTYPE (r 21, r 0, r 11, .ADD)⟩,
   ⟨338, .compressed 0x4601, .C_LI (0, r 12), .ITYPE (0, r 0, r 12, .ADDI)⟩,
   ⟨340, .compressed 0x4681, .C_LI (0, r 13), .ITYPE (0, r 0, r 13, .ADDI)⟩,
   ⟨342, .base 0xe0bff0ef, .JAL (-502, r 1), .JAL (-502, r 1)⟩,
   ⟨346, .compressed 0x86aa, .C_MV (r 13, r 10), .RTYPE (r 10, r 0, r 13, .ADD)⟩,
   ⟨348, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨350, .compressed 0x85d6, .C_MV (r 11, r 21), .RTYPE (r 21, r 0, r 11, .ADD)⟩,
   ⟨352, .compressed 0x4605, .C_LI (1, r 12), .ITYPE (1, r 0, r 12, .ADDI)⟩,
   ⟨354, .base 0xdffff0ef, .JAL (-514, r 1), .JAL (-514, r 1)⟩,
   loadSite 358 0x6082 0 (r 1),
   loadSite 360 0x6422 1 (r 8),
   loadSite 362 0x64c2 2 (r 9),
   loadSite 364 0x6962 3 (r 18),
   loadSite 366 0x7982 4 (r 19),
   loadSite 368 0x7a22 5 (r 20),
   loadSite 370 0x7ac2 6 (r 21),
   loadSite 372 0x7b62 7 (r 22),
   loadSite 374 0x6b86 8 (r 23),
   loadSite 376 0x6c26 9 (r 24),
   loadSite 378 0x6cc6 10 (r 25),
   loadSite 380 0x6d66 11 (r 26),
   loadSite 382 0x7d86 12 (r 27),
   ⟨384, .compressed 0x6165, .C_ADDI16SP 7, .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨386, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def expand : instruction → Option ExecutionResult
  | .C_LD (imm, src, dst) => some (execute_C_LD imm src dst)
  | .C_ADD (dst, src) => some (execute_C_ADD dst src)
  | i => Discv5.NodeFind.RISCV64.expand i

def executeScalar : instruction → SailM ExecutionResult
  | .MUL (rhs, lhs, dst, op) => execute_MUL rhs lhs dst op
  | .DIV (rhs, lhs, dst, unsigned) => execute_DIV rhs lhs dst unsigned
  | i => Discv5.NodeFind.RISCV64.executeScalar i

def execute (i : instruction) : SailM ExecutionResult :=
  match expand i with
  | some (.ExecuteAs scalar) => executeScalar scalar
  | _ => executeScalar i

def retireDecoded (width : Nat) (i : instruction) : SailM Bool := do
  let pc ← get_arch_pc ()
  set_next_pc (pc + BitVec.ofNat 64 width)
  match ← execute i with
  | .Retire_Success () =>
    tick_pc ()
    pure true
  | _ => pure false

end Discv5.OnFindNode.RISCV64
