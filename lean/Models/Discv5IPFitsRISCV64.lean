import Models.Discv5IPFitsRISCV64Image
import Models.Discv5BucketRISCV64
import Models.Discv5IPLANRISCV64Replay
import Reference.Discv5IPFits

noncomputable section

namespace Discv5.IPFits.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.LogDistance.RISCV64 (Site)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def sites : List Site :=
  [⟨0, .compressed 0x7159, .C_ADDI16SP (-7), .ITYPE (-112, r 2, r 2, .ADDI)⟩,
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
   ⟨28, .compressed 0x8d2a, .C_MV (r 26, r 10), .RTYPE (r 10, r 0, r 26, .ADD)⟩,
   ⟨30, .compressed 0x84ae, .C_MV (r 9, r 11), .RTYPE (r 11, r 0, r 9, .ADD)⟩,
   ⟨32, .compressed 0x8932, .C_MV (r 18, r 12), .RTYPE (r 12, r 0, r 18, .ADD)⟩,
   ⟨34, .compressed 0x89b6, .C_MV (r 19, r 13), .RTYPE (r 13, r 0, r 19, .ADD)⟩,
   ⟨36, .base 0x008d3c83, .LOAD (8, r 26, r 25, false, 8), .LOAD (8, r 26, r 25, false, 8)⟩,
   ⟨40, .compressed 0x6885, .C_LUI (1, r 17), .UTYPE (1, r 17, .LUI)⟩,
   ⟨42, .base 0x80888893, .ITYPE ((-2040), r 17, r 17, .ADDI), .ITYPE ((-2040), r 17, r 17, .ADDI)⟩,
   ⟨46, .compressed 0x98e6, .C_ADD (r 17, r 25), .RTYPE (r 25, r 17, r 17, .ADD)⟩,
   ⟨48, .base 0x0008b283, .LOAD (0, r 17, r 5, false, 8), .LOAD (0, r 17, r 5, false, 8)⟩,
   ⟨52, .compressed 0x6885, .C_LUI (1, r 17), .UTYPE (1, r 17, .LUI)⟩,
   ⟨54, .base 0x81088893, .ITYPE ((-2032), r 17, r 17, .ADDI), .ITYPE ((-2032), r 17, r 17, .ADDI)⟩,
   ⟨58, .compressed 0x98e6, .C_ADD (r 17, r 25), .RTYPE (r 25, r 17, r 17, .ADD)⟩,
   ⟨60, .base 0x0008b303, .LOAD (0, r 17, r 6, false, 8), .LOAD (0, r 17, r 6, false, 8)⟩,
   ⟨64, .base 0x0062e2b3, .RTYPE (r 6, r 5, r 5, .OR), .RTYPE (r 6, r 5, r 5, .OR)⟩,
   ⟨68, .base 0x0c028963, .BTYPE (210, r 0, r 5, .BEQ), .BTYPE (210, r 0, r 5, .BEQ)⟩,
   ⟨72, .compressed 0x6885, .C_LUI (1, r 17), .UTYPE (1, r 17, .LUI)⟩,
   ⟨74, .base 0x82888893, .ITYPE ((-2008), r 17, r 17, .ADDI), .ITYPE ((-2008), r 17, r 17, .ADDI)⟩,
   ⟨78, .compressed 0x98e6, .C_ADD (r 17, r 25), .RTYPE (r 25, r 17, r 17, .ADD)⟩,
   ⟨80, .base 0x0008b283, .LOAD (0, r 17, r 5, false, 8), .LOAD (0, r 17, r 5, false, 8)⟩,
   ⟨84, .base 0x00029663, .BTYPE (12, r 0, r 5, .BNE), .BTYPE (12, r 0, r 5, .BNE)⟩,
   ⟨88, .compressed 0x8526, .C_MV (r 10, r 9), .RTYPE (r 9, r 0, r 10, .ADD)⟩,
   ⟨90, .base 0xeb7ff0ef, .JAL ((-330), r 1), .JAL ((-330), r 1)⟩,
   ⟨94, .compressed 0xed45, .C_BNEZ (92, c 2), .BTYPE (184, r 0, r 10, .BNE)⟩,
   ⟨96, .base 0x0084b283, .LOAD (8, r 9, r 5, false, 8), .LOAD (8, r 9, r 5, false, 8)⟩,
   ⟨100, .compressed 0x6885, .C_LUI (1, r 17), .UTYPE (1, r 17, .LUI)⟩,
   ⟨102, .base 0x81888893, .ITYPE ((-2024), r 17, r 17, .ADDI), .ITYPE ((-2024), r 17, r 17, .ADDI)⟩,
   ⟨106, .compressed 0x98e6, .C_ADD (r 17, r 25), .RTYPE (r 25, r 17, r 17, .ADD)⟩,
   ⟨108, .base 0x0008bc03, .LOAD (0, r 17, r 24, false, 8), .LOAD (0, r 17, r 24, false, 8)⟩,
   ⟨112, .compressed 0x4311, .C_LI (4, r 6), .ITYPE (4, r 0, r 6, .ADDI)⟩,
   ⟨114, .base 0x00628863, .BTYPE (16, r 6, r 5, .BEQ), .BTYPE (16, r 6, r 5, .BEQ)⟩,
   ⟨118, .compressed 0x6885, .C_LUI (1, r 17), .UTYPE (1, r 17, .LUI)⟩,
   ⟨120, .base 0x82088893, .ITYPE ((-2016), r 17, r 17, .ADDI), .ITYPE ((-2016), r 17, r 17, .ADDI)⟩,
   ⟨124, .compressed 0x98e6, .C_ADD (r 17, r 25), .RTYPE (r 25, r 17, r 17, .ADD)⟩,
   ⟨126, .base 0x0008bc03, .LOAD (0, r 17, r 24, false, 8), .LOAD (0, r 17, r 24, false, 8)⟩,
   ⟨130, .compressed 0x6885, .C_LUI (1, r 17), .UTYPE (1, r 17, .LUI)⟩,
   ⟨132, .base 0x83088893, .ITYPE ((-2000), r 17, r 17, .ADDI), .ITYPE ((-2000), r 17, r 17, .ADDI)⟩,
   ⟨136, .base 0x011c8a33, .RTYPE (r 17, r 25, r 20, .ADD), .RTYPE (r 17, r 25, r 20, .ADD)⟩,
   ⟨140, .base 0x1ba00a93, .ITYPE (442, r 0, r 21, .ADDI), .ITYPE (442, r 0, r 21, .ADDI)⟩,
   ⟨144, .compressed 0x4b01, .C_LI (0, r 22), .ITYPE (0, r 0, r 22, .ADDI)⟩,
   ⟨146, .compressed 0x4b81, .C_LI (0, r 23), .ITYPE (0, r 0, r 23, .ADDI)⟩,
   ⟨148, .base 0x068a4283, .LOAD (104, r 20, r 5, true, 1), .LOAD (104, r 20, r 5, true, 1)⟩,
   ⟨152, .base 0x04028563, .BTYPE (74, r 0, r 5, .BEQ), .BTYPE (74, r 0, r 5, .BEQ)⟩,
   ⟨156, .base 0x053a0363, .BTYPE (70, r 19, r 20, .BEQ), .BTYPE (70, r 19, r 20, .BEQ)⟩,
   ⟨160, .base 0x050a3283, .LOAD (80, r 20, r 5, false, 8), .LOAD (80, r 20, r 5, false, 8)⟩,
   ⟨164, .base 0x0084b303, .LOAD (8, r 9, r 6, false, 8), .LOAD (8, r 9, r 6, false, 8)⟩,
   ⟨168, .base 0x02629d63, .BTYPE (58, r 6, r 5, .BNE), .BTYPE (58, r 6, r 5, .BNE)⟩,
   ⟨172, .base 0x058a0513, .ITYPE (88, r 20, r 10, .ADDI), .ITYPE (88, r 20, r 10, .ADDI)⟩,
   ⟨176, .base 0x01048593, .ITYPE (16, r 9, r 11, .ADDI), .ITYPE (16, r 9, r 11, .ADDI)⟩,
   ⟨180, .compressed 0x8662, .C_MV (r 12, r 24), .RTYPE (r 24, r 0, r 12, .ADD)⟩,
   ⟨182, .base 0xf0bff0ef, .JAL ((-246), r 1), .JAL ((-246), r 1)⟩,
   ⟨186, .compressed 0xc505, .C_BEQZ (20, c 2), .BTYPE (40, r 0, r 10, .BEQ)⟩,
   ⟨188, .compressed 0x6885, .C_LUI (1, r 17), .UTYPE (1, r 17, .LUI)⟩,
   ⟨190, .base 0x82888893, .ITYPE ((-2008), r 17, r 17, .ADDI), .ITYPE ((-2008), r 17, r 17, .ADDI)⟩,
   ⟨194, .compressed 0x98e6, .C_ADD (r 17, r 25), .RTYPE (r 25, r 17, r 17, .ADD)⟩,
   ⟨196, .base 0x0008b283, .LOAD (0, r 17, r 5, false, 8), .LOAD (0, r 17, r 5, false, 8)⟩,
   ⟨200, .base 0x00029763, .BTYPE (14, r 0, r 5, .BNE), .BTYPE (14, r 0, r 5, .BNE)⟩,
   ⟨204, .base 0x048a0513, .ITYPE (72, r 20, r 10, .ADDI), .ITYPE (72, r 20, r 10, .ADDI)⟩,
   ⟨208, .base 0xe41ff0ef, .JAL ((-448), r 1), .JAL ((-448), r 1)⟩,
   ⟨212, .compressed 0xe519, .C_BNEZ (7, c 2), .BTYPE (14, r 0, r 10, .BNE)⟩,
   ⟨214, .compressed 0x0b05, .C_ADDI (1, r 22), .ITYPE (1, r 22, r 22, .ADDI)⟩,
   ⟨216, .base 0x069a4283, .LOAD (105, r 20, r 5, true, 1), .LOAD (105, r 20, r 5, true, 1)⟩,
   ⟨220, .base 0x01229363, .BTYPE (6, r 18, r 5, .BNE), .BTYPE (6, r 18, r 5, .BNE)⟩,
   ⟨224, .compressed 0x0b85, .C_ADDI (1, r 23), .ITYPE (1, r 23, r 23, .ADDI)⟩,
   ⟨226, .base 0x1c0a0a13, .ITYPE (448, r 20, r 20, .ADDI), .ITYPE (448, r 20, r 20, .ADDI)⟩,
   ⟨230, .compressed 0x1afd, .C_ADDI ((-1), r 21), .ITYPE ((-1), r 21, r 21, .ADDI)⟩,
   ⟨232, .base 0xfa0a96e3, .BTYPE ((-84), r 0, r 21, .BNE), .BTYPE ((-84), r 0, r 21, .BNE)⟩,
   ⟨236, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨238, .compressed 0x6885, .C_LUI (1, r 17), .UTYPE (1, r 17, .LUI)⟩,
   ⟨240, .base 0x81088893, .ITYPE ((-2032), r 17, r 17, .ADDI), .ITYPE ((-2032), r 17, r 17, .ADDI)⟩,
   ⟨244, .compressed 0x98e6, .C_ADD (r 17, r 25), .RTYPE (r 25, r 17, r 17, .ADD)⟩,
   ⟨246, .base 0x0008b283, .LOAD (0, r 17, r 5, false, 8), .LOAD (0, r 17, r 5, false, 8)⟩,
   ⟨250, .base 0x00028463, .BTYPE (8, r 0, r 5, .BEQ), .BTYPE (8, r 0, r 5, .BEQ)⟩,
   ⟨254, .base 0x005b7d63, .BTYPE (26, r 5, r 22, .BGEU), .BTYPE (26, r 5, r 22, .BGEU)⟩,
   ⟨258, .compressed 0x6885, .C_LUI (1, r 17), .UTYPE (1, r 17, .LUI)⟩,
   ⟨260, .base 0x80888893, .ITYPE ((-2040), r 17, r 17, .ADDI), .ITYPE ((-2040), r 17, r 17, .ADDI)⟩,
   ⟨264, .compressed 0x98e6, .C_ADD (r 17, r 25), .RTYPE (r 25, r 17, r 17, .ADD)⟩,
   ⟨266, .base 0x0008b283, .LOAD (0, r 17, r 5, false, 8), .LOAD (0, r 17, r 5, false, 8)⟩,
   ⟨270, .base 0x00028463, .BTYPE (8, r 0, r 5, .BEQ), .BTYPE (8, r 0, r 5, .BEQ)⟩,
   ⟨274, .base 0x005bf363, .BTYPE (6, r 5, r 23, .BGEU), .BTYPE (6, r 5, r 23, .BGEU)⟩,
   ⟨278, .compressed 0x4505, .C_LI (1, r 10), .ITYPE (1, r 0, r 10, .ADDI)⟩,
   ⟨280, .compressed 0x6082, .C_LDSP (0, r 1), .LOAD (0, r 2, r 1, false, 8)⟩,
   ⟨282, .compressed 0x6422, .C_LDSP (1, r 8), .LOAD (8, r 2, r 8, false, 8)⟩,
   ⟨284, .compressed 0x64c2, .C_LDSP (2, r 9), .LOAD (16, r 2, r 9, false, 8)⟩,
   ⟨286, .compressed 0x6962, .C_LDSP (3, r 18), .LOAD (24, r 2, r 18, false, 8)⟩,
   ⟨288, .compressed 0x7982, .C_LDSP (4, r 19), .LOAD (32, r 2, r 19, false, 8)⟩,
   ⟨290, .compressed 0x7a22, .C_LDSP (5, r 20), .LOAD (40, r 2, r 20, false, 8)⟩,
   ⟨292, .compressed 0x7ac2, .C_LDSP (6, r 21), .LOAD (48, r 2, r 21, false, 8)⟩,
   ⟨294, .compressed 0x7b62, .C_LDSP (7, r 22), .LOAD (56, r 2, r 22, false, 8)⟩,
   ⟨296, .compressed 0x6b86, .C_LDSP (8, r 23), .LOAD (64, r 2, r 23, false, 8)⟩,
   ⟨298, .compressed 0x6c26, .C_LDSP (9, r 24), .LOAD (72, r 2, r 24, false, 8)⟩,
   ⟨300, .compressed 0x6cc6, .C_LDSP (10, r 25), .LOAD (80, r 2, r 25, false, 8)⟩,
   ⟨302, .compressed 0x6d66, .C_LDSP (11, r 26), .LOAD (88, r 2, r 26, false, 8)⟩,
   ⟨304, .compressed 0x7d86, .C_LDSP (12, r 27), .LOAD (96, r 2, r 27, false, 8)⟩,
   ⟨306, .compressed 0x6165, .C_ADDI16SP 7, .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨308, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def expand : instruction → Option ExecutionResult
  | .C_LUI (imm, dst) => some (execute_C_LUI imm dst)
  | .C_ADD (dst, src) => some (execute_C_ADD dst src)
  | .C_BEQZ (imm, src) => some (execute_C_BEQZ imm src)
  | .C_BNEZ (imm, src) => some (execute_C_BNEZ imm src)
  | i => Discv5.Bucket.RISCV64.expand i

def executeScalar : instruction → SailM ExecutionResult
  | .UTYPE (imm, dst, op) => execute_UTYPE imm dst op
  | i => Discv5.Bucket.RISCV64.executeScalar i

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

end Discv5.IPFits.RISCV64
