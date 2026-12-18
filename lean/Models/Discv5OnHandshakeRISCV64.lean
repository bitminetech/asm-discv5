import Models.Discv5OnHandshakeImage
import Models.Discv5NodeFindRISCV64

namespace Discv5.OnHandshake.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.LogDistance.RISCV64 (Encoding Site)
open Discv5.Bucket.RISCV64 (storeSite loadSite)

private abbrev r : BitVec 5 → regidx := .Regidx

private abbrev c : BitVec 3 → cregidx := .Cregidx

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
   ⟨30, .base 0x008d3983, .LOAD (8, r 26, r 19, false, 8), .LOAD (8, r 26, r 19, false, 8)⟩,
   ⟨34, .base 0x0b0d0a13, .ITYPE (176, r 26, r 20, .ADDI), .ITYPE (176, r 26, r 20, .ADDI)⟩,
   ⟨38, .compressed 0x85d2, .C_MV (r 11, r 20), .RTYPE (r 20, r 0, r 11, .ADD)⟩,
   ⟨40, .base 0x020d0613, .ITYPE (32, r 26, r 12, .ADDI), .ITYPE (32, r 26, r 12, .ADDI)⟩,
   ⟨44, .compressed 0x4681, .C_LI (0, r 13), .ITYPE (0, r 0, r 13, .ADDI)⟩,
   ⟨46, .base 0xeb3fd0ef, .JAL (-8526, r 1), .JAL (-8526, r 1)⟩,
   ⟨50, .base 0x14050763, .BTYPE (334, r 0, r 10, .BEQ), .BTYPE (334, r 0, r 10, .BEQ)⟩,
   ⟨54, .compressed 0x84aa, .C_MV (r 9, r 10), .RTYPE (r 10, r 0, r 9, .ADD)⟩,
   ⟨56, .compressed 0x4a81, .C_LI (0, r 21), .ITYPE (0, r 0, r 21, .ADDI)⟩,
   ⟨58, .base 0x160d3283, .LOAD (352, r 26, r 5, false, 8), .LOAD (352, r 26, r 5, false, 8)⟩,
   ⟨62, .base 0x04028963, .BTYPE (82, r 0, r 5, .BEQ), .BTYPE (82, r 0, r 5, .BEQ)⟩,
   ⟨66, .compressed 0x688d, .C_LUI (3, r 17), .UTYPE (3, r 17, .LUI)⟩,
   ⟨68, .base 0x4e088893, .ITYPE (1248, r 17, r 17, .ADDI), .ITYPE (1248, r 17, r 17, .ADDI)⟩,
   ⟨72, .base 0x011d05b3, .RTYPE (r 17, r 26, r 11, .ADD), .RTYPE (r 17, r 26, r 11, .ADD)⟩,
   ⟨76, .compressed 0x4295, .C_LI (5, r 5), .ITYPE (5, r 0, r 5, .ADDI)⟩,
   ⟨78, .compressed 0x02ae, .C_SLLI (11, r 5), .SHIFTIOP (11, r 5, r 5, .SLLI)⟩,
   ⟨80, .base 0x0055b023, .STORE (0, r 5, r 11, 8), .STORE (0, r 5, r 11, 8)⟩,
   ⟨84, .base 0x150d0513, .ITYPE (336, r 26, r 10, .ADDI), .ITYPE (336, r 26, r 10, .ADDI)⟩,
   ⟨88, .compressed 0x6885, .C_LUI (1, r 17), .UTYPE (1, r 17, .LUI)⟩,
   ⟨90, .base 0x8d888893, .ITYPE (-1832, r 17, r 17, .ADDI), .ITYPE (-1832, r 17, r 17, .ADDI)⟩,
   ⟨94, .base 0x011d0633, .RTYPE (r 17, r 26, r 12, .ADD), .RTYPE (r 17, r 26, r 12, .ADD)⟩,
   ⟨98, .base 0x96ffc0ef, .JAL (-13970, r 1), .JAL (-13970, r 1)⟩,
   ⟨102, .base 0x10051d63, .BTYPE (282, r 0, r 10, .BNE), .BTYPE (282, r 0, r 10, .BNE)⟩,
   ⟨106, .compressed 0x6885, .C_LUI (1, r 17), .UTYPE (1, r 17, .LUI)⟩,
   ⟨108, .base 0x8d888893, .ITYPE (-1832, r 17, r 17, .ADDI), .ITYPE (-1832, r 17, r 17, .ADDI)⟩,
   ⟨112, .base 0x011d0533, .RTYPE (r 17, r 26, r 10, .ADD), .RTYPE (r 17, r 26, r 10, .ADD)⟩,
   ⟨116, .compressed 0x85d2, .C_MV (r 11, r 20), .RTYPE (r 20, r 0, r 11, .ADD)⟩,
   ⟨118, .base 0x02000613, .ITYPE (32, r 0, r 12, .ADDI), .ITYPE (32, r 0, r 12, .ADDI)⟩,
   ⟨122, .base 0xe06fc0ef, .JAL (-14842, r 1), .JAL (-14842, r 1)⟩,
   ⟨126, .base 0x10050163, .BTYPE (258, r 0, r 10, .BEQ), .BTYPE (258, r 0, r 10, .BEQ)⟩,
   ⟨130, .compressed 0x6885, .C_LUI (1, r 17), .UTYPE (1, r 17, .LUI)⟩,
   ⟨132, .base 0x8f888893, .ITYPE (-1800, r 17, r 17, .ADDI), .ITYPE (-1800, r 17, r 17, .ADDI)⟩,
   ⟨136, .base 0x011d0933, .RTYPE (r 17, r 26, r 18, .ADD), .RTYPE (r 17, r 26, r 18, .ADD)⟩,
   ⟨140, .compressed 0x4a85, .C_LI (1, r 21), .ITYPE (1, r 0, r 21, .ADDI)⟩,
   ⟨142, .compressed 0xa809, .C_J 9, .JAL (18, r 0)⟩,
   ⟨144, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨146, .compressed 0x85d2, .C_MV (r 11, r 20), .RTYPE (r 20, r 0, r 11, .ADD)⟩,
   ⟨148, .base 0x89cfe0ef, .JAL (-8036, r 1), .JAL (-8036, r 1)⟩,
   ⟨152, .base 0x0e050463, .BTYPE (232, r 0, r 10, .BEQ), .BTYPE (232, r 0, r 10, .BEQ)⟩,
   ⟨156, .base 0x02050913, .ITYPE (32, r 10, r 18, .ADDI), .ITYPE (32, r 10, r 18, .ADDI)⟩,
   ⟨160, .compressed 0x854a, .C_MV (r 10, r 18), .RTYPE (r 18, r 0, r 10, .ADD)⟩,
   ⟨162, .base 0x04848593, .ITYPE (72, r 9, r 11, .ADDI), .ITYPE (72, r 9, r 11, .ADDI)⟩,
   ⟨166, .base 0x088d0613, .ITYPE (136, r 26, r 12, .ADDI), .ITYPE (136, r 26, r 12, .ADDI)⟩,
   ⟨170, .base 0x04898693, .ITYPE (72, r 19, r 13, .ADDI), .ITYPE (72, r 19, r 13, .ADDI)⟩,
   ⟨174, .compressed 0x688d, .C_LUI (3, r 17), .UTYPE (3, r 17, .LUI)⟩,
   ⟨176, .base 0xb0888893, .ITYPE (-1272, r 17, r 17, .ADDI), .ITYPE (-1272, r 17, r 17, .ADDI)⟩,
   ⟨180, .base 0x011d0733, .RTYPE (r 17, r 26, r 14, .ADD), .RTYPE (r 17, r 26, r 14, .ADD)⟩,
   ⟨184, .base 0xe68fd0ef, .JAL (-10648, r 1), .JAL (-10648, r 1)⟩,
   ⟨188, .compressed 0xe171, .C_BNEZ (98, c 2), .BTYPE (196, r 0, r 10, .BNE)⟩,
   ⟨190, .compressed 0x688d, .C_LUI (3, r 17), .UTYPE (3, r 17, .LUI)⟩,
   ⟨192, .base 0xb0888893, .ITYPE (-1272, r 17, r 17, .ADDI), .ITYPE (-1272, r 17, r 17, .ADDI)⟩,
   ⟨196, .base 0x011d02b3, .RTYPE (r 17, r 26, r 5, .ADD), .RTYPE (r 17, r 26, r 5, .ADD)⟩,
   ⟨200, .base 0x0002b283, .LOAD (0, r 5, r 5, false, 8), .LOAD (0, r 5, r 5, false, 8)⟩,
   ⟨204, .compressed 0x4885, .C_LI (1, r 17), .ITYPE (1, r 0, r 17, .ADDI)⟩,
   ⟨206, .base 0x0b129963, .BTYPE (178, r 17, r 5, .BNE), .BTYPE (178, r 17, r 5, .BNE)⟩,
   ⟨210, .compressed 0x688d, .C_LUI (3, r 17), .UTYPE (3, r 17, .LUI)⟩,
   ⟨212, .base 0xb1088893, .ITYPE (-1264, r 17, r 17, .ADDI), .ITYPE (-1264, r 17, r 17, .ADDI)⟩,
   ⟨216, .base 0x011d0533, .RTYPE (r 17, r 26, r 10, .ADD), .RTYPE (r 17, r 26, r 10, .ADD)⟩,
   ⟨220, .compressed 0x85d2, .C_MV (r 11, r 20), .RTYPE (r 20, r 0, r 11, .ADD)⟩,
   ⟨222, .base 0x02000613, .ITYPE (32, r 0, r 12, .ADDI), .ITYPE (32, r 0, r 12, .ADDI)⟩,
   ⟨226, .base 0xd6efc0ef, .JAL (-14994, r 1), .JAL (-14994, r 1)⟩,
   ⟨230, .base 0x04898593, .ITYPE (72, r 19, r 11, .ADDI), .ITYPE (72, r 19, r 11, .ADDI)⟩,
   ⟨234, .base 0x02000613, .ITYPE (32, r 0, r 12, .ADDI), .ITYPE (32, r 0, r 12, .ADDI)⟩,
   ⟨238, .base 0xd62fc0ef, .JAL (-15006, r 1), .JAL (-15006, r 1)⟩,
   ⟨242, .compressed 0x854e, .C_MV (r 10, r 19), .RTYPE (r 19, r 0, r 10, .ADD)⟩,
   ⟨244, .base 0x128d0593, .ITYPE (296, r 26, r 11, .ADDI), .ITYPE (296, r 26, r 11, .ADDI)⟩,
   ⟨248, .base 0x04848613, .ITYPE (72, r 9, r 12, .ADDI), .ITYPE (72, r 9, r 12, .ADDI)⟩,
   ⟨252, .compressed 0x688d, .C_LUI (3, r 17), .UTYPE (3, r 17, .LUI)⟩,
   ⟨254, .base 0xb1088893, .ITYPE (-1264, r 17, r 17, .ADDI), .ITYPE (-1264, r 17, r 17, .ADDI)⟩,
   ⟨258, .base 0x011d06b3, .RTYPE (r 17, r 26, r 13, .ADD), .RTYPE (r 17, r 26, r 13, .ADD)⟩,
   ⟨262, .compressed 0x688d, .C_LUI (3, r 17), .UTYPE (3, r 17, .LUI)⟩,
   ⟨264, .base 0x30888893, .ITYPE (776, r 17, r 17, .ADDI), .ITYPE (776, r 17, r 17, .ADDI)⟩,
   ⟨268, .base 0x011d0733, .RTYPE (r 17, r 26, r 14, .ADD), .RTYPE (r 17, r 26, r 14, .ADD)⟩,
   ⟨272, .base 0xc30fd0ef, .JAL (-11216, r 1), .JAL (-11216, r 1)⟩,
   ⟨276, .compressed 0xe535, .C_BNEZ (54, c 2), .BTYPE (108, r 0, r 10, .BNE)⟩,
   ⟨278, .base 0x088d0513, .ITYPE (136, r 26, r 10, .ADDI), .ITYPE (136, r 26, r 10, .ADDI)⟩,
   ⟨282, .compressed 0x688d, .C_LUI (3, r 17), .UTYPE (3, r 17, .LUI)⟩,
   ⟨284, .base 0x30888893, .ITYPE (776, r 17, r 17, .ADDI), .ITYPE (776, r 17, r 17, .ADDI)⟩,
   ⟨288, .base 0x011d05b3, .RTYPE (r 17, r 26, r 11, .ADD), .RTYPE (r 17, r 26, r 11, .ADD)⟩,
   ⟨292, .compressed 0x6889, .C_LUI (2, r 17), .UTYPE (2, r 17, .LUI)⟩,
   ⟨294, .base 0xf9088893, .ITYPE (-112, r 17, r 17, .ADDI), .ITYPE (-112, r 17, r 17, .ADDI)⟩,
   ⟨298, .base 0x011d0633, .RTYPE (r 17, r 26, r 12, .ADD), .RTYPE (r 17, r 26, r 12, .ADD)⟩,
   ⟨302, .compressed 0x6885, .C_LUI (1, r 17), .UTYPE (1, r 17, .LUI)⟩,
   ⟨304, .base 0x56088893, .ITYPE (1376, r 17, r 17, .ADDI), .ITYPE (1376, r 17, r 17, .ADDI)⟩,
   ⟨308, .base 0x011d06b3, .RTYPE (r 17, r 26, r 13, .ADD), .RTYPE (r 17, r 26, r 13, .ADD)⟩,
   ⟨312, .base 0x8f8fd0ef, .JAL (-12040, r 1), .JAL (-12040, r 1)⟩,
   ⟨316, .compressed 0xe131, .C_BNEZ (34, c 2), .BTYPE (68, r 0, r 10, .BNE)⟩,
   ⟨318, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨320, .compressed 0x85d2, .C_MV (r 11, r 20), .RTYPE (r 20, r 0, r 11, .ADD)⟩,
   ⟨322, .base 0x020d0613, .ITYPE (32, r 26, r 12, .ADDI), .ITYPE (32, r 26, r 12, .ADDI)⟩,
   ⟨326, .compressed 0x688d, .C_LUI (3, r 17), .UTYPE (3, r 17, .LUI)⟩,
   ⟨328, .base 0x31888893, .ITYPE (792, r 17, r 17, .ADDI), .ITYPE (792, r 17, r 17, .ADDI)⟩,
   ⟨332, .base 0x011d06b3, .RTYPE (r 17, r 26, r 13, .ADD), .RTYPE (r 17, r 26, r 13, .ADD)⟩,
   ⟨336, .compressed 0x688d, .C_LUI (3, r 17), .UTYPE (3, r 17, .LUI)⟩,
   ⟨338, .base 0x30888893, .ITYPE (776, r 17, r 17, .ADDI), .ITYPE (776, r 17, r 17, .ADDI)⟩,
   ⟨342, .base 0x011d0733, .RTYPE (r 17, r 26, r 14, .ADD), .RTYPE (r 17, r 26, r 14, .ADD)⟩,
   ⟨346, .base 0xcb7fd0ef, .JAL (-9034, r 1), .JAL (-9034, r 1)⟩,
   ⟨350, .base 0x0404b023, .STORE (64, r 0, r 9, 8), .STORE (64, r 0, r 9, 8)⟩,
   ⟨354, .base 0x000a8c63, .BTYPE (24, r 0, r 21, .BEQ), .BTYPE (24, r 0, r 21, .BEQ)⟩,
   ⟨358, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨360, .compressed 0x6885, .C_LUI (1, r 17), .UTYPE (1, r 17, .LUI)⟩,
   ⟨362, .base 0x8d888893, .ITYPE (-1832, r 17, r 17, .ADDI), .ITYPE (-1832, r 17, r 17, .ADDI)⟩,
   ⟨366, .base 0x011d05b3, .RTYPE (r 17, r 26, r 11, .ADD), .RTYPE (r 17, r 26, r 11, .ADD)⟩,
   ⟨370, .base 0x150d0613, .ITYPE (336, r 26, r 12, .ADDI), .ITYPE (336, r 26, r 12, .ADDI)⟩,
   ⟨374, .base 0xacafe0ef, .JAL (-7478, r 1), .JAL (-7478, r 1)⟩,
   ⟨378, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨380, .base 0x8d4ff0ef, .JAL (-3884, r 1), .JAL (-3884, r 1)⟩,
   loadSite 384 0x6082 0 (r 1),
   loadSite 386 0x6422 1 (r 8),
   loadSite 388 0x64c2 2 (r 9),
   loadSite 390 0x6962 3 (r 18),
   loadSite 392 0x7982 4 (r 19),
   loadSite 394 0x7a22 5 (r 20),
   loadSite 396 0x7ac2 6 (r 21),
   loadSite 398 0x7b62 7 (r 22),
   loadSite 400 0x6b86 8 (r 23),
   loadSite 402 0x6c26 9 (r 24),
   loadSite 404 0x6cc6 10 (r 25),
   loadSite 406 0x6d66 11 (r 26),
   loadSite 408 0x7d86 12 (r 27),
   ⟨410, .compressed 0x6165, .C_ADDI16SP 7, .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨412, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def expand : instruction → Option ExecutionResult
  | .C_SLLI (shamt, dst) => some (execute_C_SLLI shamt dst)
  | .C_J imm => some (execute_C_J imm)
  | .C_BNEZ (imm, src) => some (execute_C_BNEZ imm src)
  | i => Discv5.NodeFind.RISCV64.expand i

def executeScalar : instruction → SailM ExecutionResult
  | .SHIFTIOP (imm, src, dst, op) => execute_SHIFTIOP imm src dst op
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

end Discv5.OnHandshake.RISCV64
