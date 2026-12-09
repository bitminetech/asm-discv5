import Models.Discv5EmitFoundRISCV64Image
import Models.Discv5ActionRISCV64
import Reference.Discv5EmitFound

noncomputable section

namespace Discv5.EmitFound.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding)
open Discv5.Bucket.RISCV64 (loadSite storeSite)
open Discv5.Action.RISCV64 (move scalar)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .compressed 0x7159, .C_ADDI16SP (-7), .ITYPE (-112, r 2, r 2, .ADDI)⟩,
   storeSite 2 0xe006 0 (r 1), storeSite 4 0xe422 1 (r 8), storeSite 6 0xe826 2 (r 9),
   storeSite 8 0xec4a 3 (r 18), storeSite 10 0xf04e 4 (r 19), storeSite 12 0xf452 5 (r 20),
   storeSite 14 0xf856 6 (r 21), storeSite 16 0xfc5a 7 (r 22), storeSite 18 0xe0de 8 (r 23),
   storeSite 20 0xe4e2 9 (r 24), storeSite 22 0xe8e6 10 (r 25), storeSite 24 0xecea 11 (r 26),
   storeSite 26 0xf0ee 12 (r 27), move 28 0x8d2a (r 26) (r 10),
   ⟨30, .compressed 0x688d, .C_LUI (3, r 17), .UTYPE (3, r 17, .LUI)⟩,
   scalar 32 0x9c088893 (.ITYPE (-1600, r 17, r 17, .ADDI)),
   scalar 36 0x011d04b3 (.RTYPE (r 17, r 26, r 9, .ADD)),
   scalar 40 0x0104b903 (.LOAD (16, r 9, r 18, false, 8)),
   scalar 44 0x03f90613 (.ITYPE (63, r 18, r 12, .ADDI)),
   ⟨48, .compressed 0x9a61, .C_ANDI (-8, .Cregidx 4), .ITYPE (-8, r 12, r 12, .ANDI)⟩,
   ⟨50, .compressed 0x4589, .C_LI (2, r 11), .ITYPE (2, r 0, r 11, .ADDI)⟩,
   scalar 52 0x9acff0ef (.JAL (-3668, r 1)),
   ⟨56, .compressed 0xc905, .C_BEQZ (24, .Cregidx 2), .BTYPE (48, r 0, r 10, .BEQ)⟩,
   move 58 0x89aa (r 19) (r 10),
   scalar 60 0x0329b823 (.STORE (48, r 18, r 19, 8)),
   scalar 64 0x01098513 (.ITYPE (16, r 19, r 10, .ADDI)),
   ⟨68, .compressed 0x6885, .C_LUI (1, r 17), .UTYPE (1, r 17, .LUI)⟩,
   scalar 70 0x8d888893 (.ITYPE (-1832, r 17, r 17, .ADDI)),
   scalar 74 0x011d05b3 (.RTYPE (r 17, r 26, r 11, .ADD)),
   scalar 78 0x02000613 (.ITYPE (32, r 0, r 12, .ADDI)),
   scalar 82 0xbcffd0ef (.JAL (-9266, r 1)),
   scalar 86 0x03898513 (.ITYPE (56, r 19, r 10, .ADDI)),
   scalar 90 0x0084b283 (.LOAD (8, r 9, r 5, false, 8)),
   scalar 94 0x005485b3 (.RTYPE (r 5, r 9, r 11, .ADD)),
   move 98 0x864a (r 12) (r 18),
   scalar 100 0xbbdfd0ef (.JAL (-9284, r 1)),
   loadSite 104 0x6082 0 (r 1), loadSite 106 0x6422 1 (r 8), loadSite 108 0x64c2 2 (r 9),
   loadSite 110 0x6962 3 (r 18), loadSite 112 0x7982 4 (r 19), loadSite 114 0x7a22 5 (r 20),
   loadSite 116 0x7ac2 6 (r 21), loadSite 118 0x7b62 7 (r 22), loadSite 120 0x6b86 8 (r 23),
   loadSite 122 0x6c26 9 (r 24), loadSite 124 0x6cc6 10 (r 25), loadSite 126 0x6d66 11 (r 26),
   loadSite 128 0x7d86 12 (r 27),
   ⟨130, .compressed 0x6165, .C_ADDI16SP 7, .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨132, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def expand : instruction → Option ExecutionResult
  | .C_LUI (imm, dst) => some (execute_C_LUI imm dst)
  | .C_ANDI (imm, dst) => some (execute_C_ANDI imm dst)
  | .C_BEQZ (imm, src) => some (execute_C_BEQZ imm src)
  | ins => Discv5.Action.RISCV64.expand ins

def executeScalar : instruction → SailM ExecutionResult
  | .UTYPE (imm, dest, kind) => execute_UTYPE imm dest kind
  | i => Discv5.Bucket.RISCV64.executeScalar i

def execute (i : instruction) : SailM ExecutionResult :=
  match expand i with
  | some (.ExecuteAs scalar) => executeScalar scalar
  | _ => executeScalar i

def actionPC (base : Address) : Address := base - 3616#64
def copyPC (base : Address) : Address := base - 9184#64
def actionResume (base : Address) : Address := base + 56#64
def idResume (base : Address) : Address := base + 86#64
def copyResume (base : Address) : Address := base + 104#64

end Discv5.EmitFound.RISCV64
