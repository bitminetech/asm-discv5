import Models.Discv5TimersImage
import Models.Discv5NodeFindRISCV64

namespace Discv5.Timers.RISCV64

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
   ⟨30, .base 0x008d3483, .LOAD (8, r 26, r 9, false, 8), .LOAD (8, r 26, r 9, false, 8)⟩,
   ⟨34, .base 0x018d3a03, .LOAD (24, r 26, r 20, false, 8), .LOAD (24, r 26, r 20, false, 8)⟩,
   ⟨38, .base 0x000398b7, .UTYPE (57, r 17, .LUI), .UTYPE (57, r 17, .LUI)⟩,
   ⟨42, .base 0xeb088893, .ITYPE ((-336), r 17, r 17, .ADDI), .ITYPE ((-336), r 17, r 17, .ADDI)⟩,
   ⟨46, .base 0x01148933, .RTYPE (r 17, r 9, r 18, .ADD), .RTYPE (r 17, r 9, r 18, .ADD)⟩,
   ⟨50, .base 0x02000993, .ITYPE (32, r 0, r 19, .ADDI), .ITYPE (32, r 0, r 19, .ADDI)⟩,
   ⟨54, .base 0x07c94283, .LOAD (124, r 18, r 5, true, 1), .LOAD (124, r 18, r 5, true, 1)⟩,
   ⟨58, .base 0x00028e63, .BTYPE (28, r 0, r 5, .BEQ), .BTYPE (28, r 0, r 5, .BEQ)⟩,
   ⟨62, .base 0x08093283, .LOAD (128, r 18, r 5, false, 8), .LOAD (128, r 18, r 5, false, 8)⟩,
   ⟨66, .base 0x005a6a63, .BTYPE (20, r 5, r 20, .BLTU), .BTYPE (20, r 5, r 20, .BLTU)⟩,
   ⟨70, .base 0x08994283, .LOAD (137, r 18, r 5, true, 1), .LOAD (137, r 18, r 5, true, 1)⟩,
   ⟨74, .base 0x00503633, .RTYPE (r 5, r 0, r 12, .SLTU), .RTYPE (r 5, r 0, r 12, .SLTU)⟩,
   ⟨78, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨80, .compressed 0x85ca, .C_MV (r 11, r 18), .RTYPE (r 18, r 0, r 11, .ADD)⟩,
   ⟨82, .base 0xffefe0ef, .JAL (-6146, r 1), .JAL (-6146, r 1)⟩,
   ⟨86, .base 0x09890913, .ITYPE (152, r 18, r 18, .ADDI), .ITYPE (152, r 18, r 18, .ADDI)⟩,
   ⟨90, .compressed 0x19fd, .C_ADDI ((-1), r 19), .ITYPE ((-1), r 19, r 19, .ADDI)⟩,
   ⟨92, .base 0xfc099de3, .BTYPE (-38, r 0, r 19, .BNE), .BTYPE (-38, r 0, r 19, .BNE)⟩,
   ⟨96, .base 0x0a04b283, .LOAD (160, r 9, r 5, false, 8), .LOAD (160, r 9, r 5, false, 8)⟩,
   ⟨100, .base 0x065a6b63, .BTYPE (118, r 5, r 20, .BLTU), .BTYPE (118, r 5, r 20, .BLTU)⟩,
   ⟨104, .base 0x3e8a0293, .ITYPE (1000, r 20, r 5, .ADDI), .ITYPE (1000, r 20, r 5, .ADDI)⟩,
   ⟨108, .base 0x0a54b023, .STORE (160, r 5, r 9, 8), .STORE (160, r 5, r 9, 8)⟩,
   ⟨112, .compressed 0x6885, .C_LUI (1, r 17), .UTYPE (1, r 17, .LUI)⟩,
   ⟨114, .base 0x83088893, .ITYPE ((-2000), r 17, r 17, .ADDI), .ITYPE ((-2000), r 17, r 17, .ADDI)⟩,
   ⟨118, .base 0x01148933, .RTYPE (r 17, r 9, r 18, .ADD), .RTYPE (r 17, r 9, r 18, .ADD)⟩,
   ⟨122, .base 0x1ba00993, .ITYPE (442, r 0, r 19, .ADDI), .ITYPE (442, r 0, r 19, .ADDI)⟩,
   ⟨126, .compressed 0x4a81, .C_LI (0, r 21), .ITYPE (0, r 0, r 21, .ADDI)⟩,
   ⟨128, .base 0x06894283, .LOAD (104, r 18, r 5, true, 1), .LOAD (104, r 18, r 5, true, 1)⟩,
   ⟨132, .compressed 0x4885, .C_LI (1, r 17), .ITYPE (1, r 0, r 17, .ADDI)⟩,
   ⟨134, .base 0x03129163, .BTYPE (34, r 17, r 5, .BNE), .BTYPE (34, r 17, r 5, .BNE)⟩,
   ⟨138, .base 0x06c94283, .LOAD (108, r 18, r 5, true, 1), .LOAD (108, r 18, r 5, true, 1)⟩,
   ⟨142, .base 0x00029d63, .BTYPE (26, r 0, r 5, .BNE), .BTYPE (26, r 0, r 5, .BNE)⟩,
   ⟨146, .base 0x08093283, .LOAD (128, r 18, r 5, false, 8), .LOAD (128, r 18, r 5, false, 8)⟩,
   ⟨150, .base 0x005a6963, .BTYPE (18, r 5, r 20, .BLTU), .BTYPE (18, r 5, r 20, .BLTU)⟩,
   ⟨154, .base 0x000a8663, .BTYPE (12, r 0, r 21, .BEQ), .BTYPE (12, r 0, r 21, .BEQ)⟩,
   ⟨158, .base 0x080ab303, .LOAD (128, r 21, r 6, false, 8), .LOAD (128, r 21, r 6, false, 8)⟩,
   ⟨162, .base 0x0062f363, .BTYPE (6, r 6, r 5, .BGEU), .BTYPE (6, r 6, r 5, .BGEU)⟩,
   ⟨166, .compressed 0x8aca, .C_MV (r 21, r 18), .RTYPE (r 18, r 0, r 21, .ADD)⟩,
   ⟨168, .base 0x1c090913, .ITYPE (448, r 18, r 18, .ADDI), .ITYPE (448, r 18, r 18, .ADDI)⟩,
   ⟨172, .compressed 0x19fd, .C_ADDI ((-1), r 19), .ITYPE ((-1), r 19, r 19, .ADDI)⟩,
   ⟨174, .base 0xfc0999e3, .BTYPE (-46, r 0, r 19, .BNE), .BTYPE (-46, r 0, r 19, .BNE)⟩,
   ⟨178, .base 0x020a8463, .BTYPE (40, r 0, r 21, .BEQ), .BTYPE (40, r 0, r 21, .BEQ)⟩,
   ⟨182, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨184, .compressed 0x85d6, .C_MV (r 11, r 21), .RTYPE (r 21, r 0, r 11, .ADD)⟩,
   ⟨186, .base 0x20100613, .ITYPE (513, r 0, r 12, .ADDI), .ITYPE (513, r 0, r 12, .ADDI)⟩,
   ⟨190, .compressed 0x4681, .C_LI (0, r 13), .ITYPE (0, r 0, r 13, .ADDI)⟩,
   ⟨192, .compressed 0x4701, .C_LI (0, r 14), .ITYPE (0, r 0, r 14, .ADDI)⟩,
   ⟨194, .base 0xe9efe0ef, .JAL (-6498, r 1), .JAL (-6498, r 1)⟩,
   ⟨198, .compressed 0xc911, .C_BEQZ (10, c 2), .BTYPE (20, r 0, r 10, .BEQ)⟩,
   ⟨200, .compressed 0x4285, .C_LI (1, r 5), .ITYPE (1, r 0, r 5, .ADDI)⟩,
   ⟨202, .base 0x065a8623, .STORE (108, r 5, r 21, 1), .STORE (108, r 5, r 21, 1)⟩,
   ⟨206, .compressed 0x629d, .C_LUI (7, r 5), .UTYPE (7, r 5, .LUI)⟩,
   ⟨208, .base 0x53028293, .ITYPE (1328, r 5, r 5, .ADDI), .ITYPE (1328, r 5, r 5, .ADDI)⟩,
   ⟨212, .compressed 0x92d2, .C_ADD (r 5, r 20), .RTYPE (r 20, r 5, r 5, .ADD)⟩,
   ⟨214, .base 0x085ab023, .STORE (128, r 5, r 21, 8), .STORE (128, r 5, r 21, 8)⟩,
   ⟨218, .base 0x0a84b283, .LOAD (168, r 9, r 5, false, 8), .LOAD (168, r 9, r 5, false, 8)⟩,
   ⟨222, .base 0x02028063, .BTYPE (32, r 0, r 5, .BEQ), .BTYPE (32, r 0, r 5, .BEQ)⟩,
   ⟨226, .base 0x005a6e63, .BTYPE (28, r 5, r 20, .BLTU), .BTYPE (28, r 5, r 20, .BLTU)⟩,
   ⟨230, .base 0x001b72b7, .UTYPE (439, r 5, .LUI), .UTYPE (439, r 5, .LUI)⟩,
   ⟨234, .base 0x74028293, .ITYPE (1856, r 5, r 5, .ADDI), .ITYPE (1856, r 5, r 5, .ADDI)⟩,
   ⟨238, .compressed 0x92d2, .C_ADD (r 5, r 20), .RTYPE (r 20, r 5, r 5, .ADD)⟩,
   ⟨240, .base 0x0a54b423, .STORE (168, r 5, r 9, 8), .STORE (168, r 5, r 9, 8)⟩,
   ⟨244, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨246, .base 0x04848593, .ITYPE (72, r 9, r 11, .ADDI), .ITYPE (72, r 9, r 11, .ADDI)⟩,
   ⟨250, .base 0xb77fe0ef, .JAL (-5258, r 1), .JAL (-5258, r 1)⟩,
   ⟨254, .base 0x0003a8b7, .UTYPE (58, r 17, .LUI), .UTYPE (58, r 17, .LUI)⟩,
   ⟨258, .base 0x1b088893, .ITYPE (432, r 17, r 17, .ADDI), .ITYPE (432, r 17, r 17, .ADDI)⟩,
   ⟨262, .base 0x01148933, .RTYPE (r 17, r 9, r 18, .ADD), .RTYPE (r 17, r 9, r 18, .ADD)⟩,
   ⟨266, .compressed 0x4991, .C_LI (4, r 19), .ITYPE (4, r 0, r 19, .ADDI)⟩,
   ⟨268, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨270, .compressed 0x85ca, .C_MV (r 11, r 18), .RTYPE (r 18, r 0, r 11, .ADD)⟩,
   ⟨272, .base 0xa61fe0ef, .JAL (-5536, r 1), .JAL (-5536, r 1)⟩,
   ⟨276, .base 0x73890913, .ITYPE (1848, r 18, r 18, .ADDI), .ITYPE (1848, r 18, r 18, .ADDI)⟩,
   ⟨280, .compressed 0x19fd, .C_ADDI ((-1), r 19), .ITYPE ((-1), r 19, r 19, .ADDI)⟩,
   ⟨282, .base 0xfe0999e3, .BTYPE (-14, r 0, r 19, .BNE), .BTYPE (-14, r 0, r 19, .BNE)⟩,
   loadSite 286 0x6082 0 (r 1),
   loadSite 288 0x6422 1 (r 8),
   loadSite 290 0x64c2 2 (r 9),
   loadSite 292 0x6962 3 (r 18),
   loadSite 294 0x7982 4 (r 19),
   loadSite 296 0x7a22 5 (r 20),
   loadSite 298 0x7ac2 6 (r 21),
   loadSite 300 0x7b62 7 (r 22),
   loadSite 302 0x6b86 8 (r 23),
   loadSite 304 0x6c26 9 (r 24),
   loadSite 306 0x6cc6 10 (r 25),
   loadSite 308 0x6d66 11 (r 26),
   loadSite 310 0x7d86 12 (r 27),
   ⟨312, .compressed 0x6165, .C_ADDI16SP 7, .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨314, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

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

end Discv5.Timers.RISCV64
