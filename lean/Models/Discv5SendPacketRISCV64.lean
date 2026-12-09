import Models.Discv5SendPacketRISCV64Image
import Models.Discv5ActionRISCV64
import Reference.Discv5SendPacket

noncomputable section

namespace Discv5.SendPacket.RISCV64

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
   move 30 0x84ae (r 9) (r 11),
   ⟨32, .compressed 0x6889, .C_LUI (2, r 17), .UTYPE (2, r 17, .LUI)⟩,
   scalar 34 0xa7888893 (.ITYPE (-1416, r 17, r 17, .ADDI)),
   scalar 38 0x011d0933 (.RTYPE (r 17, r 26, r 18, .ADD)),
   scalar 42 0x01093983 (.LOAD (16, r 18, r 19, false, 8)),
   scalar 46 0x03f98613 (.ITYPE (63, r 19, r 12, .ADDI)),
   ⟨50, .compressed 0x9a61, .C_ANDI (-8, .Cregidx 4), .ITYPE (-8, r 12, r 12, .ANDI)⟩,
   ⟨52, .compressed 0x4585, .C_LI (1, r 11), .ITYPE (1, r 0, r 11, .ADDI)⟩,
   scalar 54 0xf4bff0ef (.JAL (-182, r 1)),
   ⟨58, .compressed 0xc115, .C_BEQZ (18, .Cregidx 2), .BTYPE (36, r 0, r 10, .BEQ)⟩,
   move 60 0x8a2a (r 20) (r 10),
   scalar 62 0x010a0513 (.ITYPE (16, r 20, r 10, .ADDI)),
   move 66 0x85a6 (r 11) (r 9),
   scalar 68 0x02000613 (.ITYPE (32, r 0, r 12, .ADDI)),
   scalar 72 0x979fe0ef (.JAL (-5768, r 1)),
   scalar 76 0x033a3823 (.STORE (48, r 19, r 20, 8)),
   scalar 80 0x038a0513 (.ITYPE (56, r 20, r 10, .ADDI)),
   scalar 84 0x01890593 (.ITYPE (24, r 18, r 11, .ADDI)),
   move 88 0x864e (r 12) (r 19),
   scalar 90 0x967fe0ef (.JAL (-5786, r 1)),
   loadSite 94 0x6082 0 (r 1), loadSite 96 0x6422 1 (r 8), loadSite 98 0x64c2 2 (r 9),
   loadSite 100 0x6962 3 (r 18), loadSite 102 0x7982 4 (r 19), loadSite 104 0x7a22 5 (r 20),
   loadSite 106 0x7ac2 6 (r 21), loadSite 108 0x7b62 7 (r 22), loadSite 110 0x6b86 8 (r 23),
   loadSite 112 0x6c26 9 (r 24), loadSite 114 0x6cc6 10 (r 25), loadSite 116 0x6d66 11 (r 26),
   loadSite 118 0x7d86 12 (r 27),
   ⟨120, .compressed 0x6165, .C_ADDI16SP 7, .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨122, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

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

def actionPC (base : Address) : Address := base - 128#64
def copyPC (base : Address) : Address := base - 5696#64
def actionResume (base : Address) : Address := base + 58#64
def endpointResume (base : Address) : Address := base + 76#64
def copyResume (base : Address) : Address := base + 94#64

end Discv5.SendPacket.RISCV64
