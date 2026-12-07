import Models.Discv5EmitDoneImage
import Models.Discv5ActionRISCV64
import Reference.Discv5EmitDone

noncomputable section

namespace Discv5.EmitDone.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding)
open Discv5.Bucket.RISCV64 (loadSite storeSite executeScalar)
open Discv5.Action.RISCV64 (move scalar)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .compressed 0x7159, .C_ADDI16SP (-7), .ITYPE (-112, r 2, r 2, .ADDI)⟩,
   storeSite 2 0xe006 0 (r 1), storeSite 4 0xe422 1 (r 8), storeSite 6 0xe826 2 (r 9),
   storeSite 8 0xec4a 3 (r 18), storeSite 10 0xf04e 4 (r 19), storeSite 12 0xf452 5 (r 20),
   storeSite 14 0xf856 6 (r 21), storeSite 16 0xfc5a 7 (r 22), storeSite 18 0xe0de 8 (r 23),
   storeSite 20 0xe4e2 9 (r 24), storeSite 22 0xe8e6 10 (r 25), storeSite 24 0xecea 11 (r 26),
   storeSite 26 0xf0ee 12 (r 27), move 28 0x8d2a (r 26) (r 10), move 30 0x84ae (r 9) (r 11),
   move 32 0x8932 (r 18) (r 12),
   ⟨34, .compressed 0x458d, .C_LI (3, r 11), .ITYPE (3, r 0, r 11, .ADDI)⟩,
   scalar 36 0x03800613 (.ITYPE (56, r 0, r 12, .ADDI)),
   scalar 40 0x928ff0ef (.JAL (-3800, r 1)),
   ⟨44, .compressed 0xc909, .C_BEQZ (9, .Cregidx 2), .BTYPE (18, r 0, r 10, .BEQ)⟩,
   scalar 46 0x03253823 (.STORE (48, r 18, r 10, 8)),
   ⟨50, .compressed 0x0541, .C_ADDI (16, r 10), .ITYPE (16, r 10, r 10, .ADDI)⟩,
   move 52 0x85a6 (r 11) (r 9), scalar 54 0x02000613 (.ITYPE (32, r 0, r 12, .ADDI)),
   scalar 58 0xb57fd0ef (.JAL (-9386, r 1)),
   loadSite 62 0x6082 0 (r 1), loadSite 64 0x6422 1 (r 8), loadSite 66 0x64c2 2 (r 9),
   loadSite 68 0x6962 3 (r 18), loadSite 70 0x7982 4 (r 19), loadSite 72 0x7a22 5 (r 20),
   loadSite 74 0x7ac2 6 (r 21), loadSite 76 0x7b62 7 (r 22), loadSite 78 0x6b86 8 (r 23),
   loadSite 80 0x6c26 9 (r 24), loadSite 82 0x6cc6 10 (r 25), loadSite 84 0x6d66 11 (r 26),
   loadSite 86 0x7d86 12 (r 27),
   ⟨88, .compressed 0x6165, .C_ADDI16SP 7, .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨90, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def expand : instruction → Option ExecutionResult
  | .C_BEQZ (imm, src) => some (execute_C_BEQZ imm src)
  | ins => Discv5.Action.RISCV64.expand ins

def execute (i : instruction) : SailM ExecutionResult :=
  match expand i with
  | some (.ExecuteAs scalar) => executeScalar scalar
  | _ => executeScalar i

def actionPC (base : Address) : Address := base - 3760#64
def copyPC (base : Address) : Address := base - 9328#64
def actionResume (base : Address) : Address := base + 44#64
def copyResume (base : Address) : Address := base + 62#64

end Discv5.EmitDone.RISCV64
