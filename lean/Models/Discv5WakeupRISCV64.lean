import Models.Discv5ActionRISCV64
import Reference.Discv5Wakeup

noncomputable section

namespace Discv5.Wakeup.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding)
open Discv5.Bucket.RISCV64 (storeSite loadSite)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def scalar (pc : Nat) (word : BitVec 32) (i : instruction) : Site := ⟨pc, .base word, i, i⟩

def sites : List Site :=
  [⟨0, .compressed 0x7159, .C_ADDI16SP (-7), .ITYPE (-112, r 2, r 2, .ADDI)⟩,
   storeSite 2 0xe006 0 (r 1), storeSite 4 0xe422 1 (r 8),
   storeSite 6 0xe826 2 (r 9), storeSite 8 0xecea 11 (r 26),
   Discv5.Action.RISCV64.move 10 0x8d2a (r 26) (r 10),
   scalar 12 0x008d3483 (.LOAD (8, r 26, r 9, false, 8)),
   scalar 16 0x0a04b403 (.LOAD (160, r 9, r 8, false, 8)),
   scalar 20 0x0a84b703 (.LOAD (168, r 9, r 14, false, 8)),
   ⟨24, .compressed 0xcb19, .C_BEQZ (11, c 6), .BTYPE (22, r 0, r 14, .BEQ)⟩,
   scalar 26 0x008736b3 (.RTYPE (r 8, r 14, r 13, .SLTU)),
   scalar 30 0x40d006b3 (.RTYPE (r 13, r 0, r 13, .SUB)),
   scalar 34 0x00874733 (.RTYPE (r 8, r 14, r 14, .XOR)),
   scalar 38 0x00d77733 (.RTYPE (r 13, r 14, r 14, .AND)),
   scalar 42 0x00e44433 (.RTYPE (r 14, r 8, r 8, .XOR)),
   scalar 46 0x000398b7 (.UTYPE (57, r 17, .LUI)),
   scalar 50 0xeb088893 (.ITYPE (-336, r 17, r 17, .ADDI)),
   scalar 54 0x01148333 (.RTYPE (r 17, r 9, r 6, .ADD)),
   scalar 58 0x02000393 (.ITYPE (32, r 0, r 7, .ADDI)),
   scalar 62 0x07c34703 (.LOAD (124, r 6, r 14, true, 1)),
   ⟨66, .compressed 0xcb11, .C_BEQZ (10, c 6), .BTYPE (20, r 0, r 14, .BEQ)⟩,
   scalar 68 0x08033703 (.LOAD (128, r 6, r 14, false, 8)),
   scalar 72 0x008736b3 (.RTYPE (r 8, r 14, r 13, .SLTU)),
   scalar 76 0x40d006b3 (.RTYPE (r 13, r 0, r 13, .SUB)),
   ⟨80, .compressed 0x8f21, .C_XOR (c 6, c 0), .RTYPE (r 8, r 14, r 14, .XOR)⟩,
   ⟨82, .compressed 0x8f75, .C_AND (c 6, c 5), .RTYPE (r 13, r 14, r 14, .AND)⟩,
   ⟨84, .compressed 0x8c39, .C_XOR (c 0, c 6), .RTYPE (r 14, r 8, r 8, .XOR)⟩,
   scalar 86 0x09830313 (.ITYPE (152, r 6, r 6, .ADDI)),
   ⟨90, .compressed 0x13fd, .C_ADDI (-1, r 7), .ITYPE (-1, r 7, r 7, .ADDI)⟩,
   scalar 92 0xfe0391e3 (.BTYPE (-30, r 0, r 7, .BNE)),
   Discv5.Action.RISCV64.move 96 0x856a (r 10) (r 26),
   ⟨98, .compressed 0x4599, .C_LI (6, r 11), .ITYPE (6, r 0, r 11, .ADDI)⟩,
   ⟨100, .compressed 0x4661, .C_LI (24, r 12), .ITYPE (24, r 0, r 12, .ADDI)⟩,
   scalar 102 0xe0afd0ef (.JAL (-10742, r 1)),
   ⟨106, .compressed 0xc111, .C_BEQZ (2, c 2), .BTYPE (4, r 0, r 10, .BEQ)⟩,
   ⟨108, .compressed 0xe900, .C_SD (2, c 2, c 0), .STORE (16, r 8, r 10, 8)⟩,
   loadSite 110 0x6082 0 (r 1), loadSite 112 0x6422 1 (r 8),
   loadSite 114 0x64c2 2 (r 9), loadSite 116 0x6d66 11 (r 26),
   ⟨118, .compressed 0x6165, .C_ADDI16SP 7, .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨120, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List UInt8 :=
  (sites.flatMap (·.encoding.bytes)).map UInt8.ofBitVec ++ (List.replicate 10 [1, 0]).flatten

def expand : instruction → Option ExecutionResult
  | .C_BEQZ (imm, src) => some (execute_C_BEQZ imm src)
  | .C_XOR (dst, src) => some (execute_C_XOR dst src)
  | .C_AND (dst, src) => some (execute_C_AND dst src)
  | .C_SD (imm, base, src) => some (execute_C_SD imm base src)
  | i => Discv5.Action.RISCV64.expand i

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

def callerCode (base : Address) : Region := ⟨base, 142⟩
def target (base : Address) : Address := base - 10640#64
def resume (base : Address) : Address := base + 106#64

end Discv5.Wakeup.RISCV64
