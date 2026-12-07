import Models.Discv5ActionRISCV64
import Reference.Discv5LocalRecord

noncomputable section

namespace Discv5.LocalRecord.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding)
open Discv5.Bucket.RISCV64 (loadSite storeSite executeScalar)
open Discv5.Action.RISCV64 (move scalar)

private abbrev r : BitVec 5 → regidx := .Regidx

def image : List UInt8 :=
  [0x59, 0x71, 0x06, 0xe0, 0x22, 0xe4, 0x26, 0xe8, 0x4a, 0xec, 0x4e, 0xf0, 0x52, 0xf4,
   0x56, 0xf8, 0x5a, 0xfc, 0xde, 0xe0, 0xe2, 0xe4, 0xe6, 0xe8, 0xea, 0xec, 0xee, 0xf0,
   0xaa, 0x84, 0x2e, 0x89, 0x05, 0x45, 0x83, 0xb9, 0x84, 0x0b, 0x83, 0x32, 0x09, 0x00,
   0xe1, 0x48, 0x63, 0xe2, 0x12, 0x03, 0xa1, 0x12, 0x63, 0xef, 0x32, 0x01, 0x61, 0x43,
   0x23, 0x34, 0x69, 0x00, 0x23, 0x38, 0x39, 0x01, 0x13, 0x05, 0x89, 0x01, 0x93, 0x85, 0x04, 0x0c,
   0x4e, 0x86, 0xef, 0xf0, 0x6f, 0xe8, 0x01, 0x45, 0x82, 0x60, 0x22, 0x64, 0xc2, 0x64, 0x62, 0x69,
   0x82, 0x79, 0x22, 0x7a, 0xc2, 0x7a, 0x62, 0x7b, 0x86, 0x6b, 0x26, 0x6c, 0xc6, 0x6c, 0x66, 0x6d,
   0x86, 0x7d, 0x65, 0x61, 0x82, 0x80]

def sites : List Site :=
  [⟨0, .compressed 0x7159, .C_ADDI16SP (-7), .ITYPE (-112, r 2, r 2, .ADDI)⟩,
   storeSite 2 0xe006 0 (r 1), storeSite 4 0xe422 1 (r 8), storeSite 6 0xe826 2 (r 9),
   storeSite 8 0xec4a 3 (r 18), storeSite 10 0xf04e 4 (r 19), storeSite 12 0xf452 5 (r 20),
   storeSite 14 0xf856 6 (r 21), storeSite 16 0xfc5a 7 (r 22), storeSite 18 0xe0de 8 (r 23),
   storeSite 20 0xe4e2 9 (r 24), storeSite 22 0xe8e6 10 (r 25), storeSite 24 0xecea 11 (r 26),
   storeSite 26 0xf0ee 12 (r 27), move 28 0x84aa (r 9) (r 10), move 30 0x892e (r 18) (r 11),
   ⟨32, .compressed 0x4505, .C_LI (1, r 10), .ITYPE (1, r 0, r 10, .ADDI)⟩,
   scalar 34 0x0b84b983 (.LOAD (184, r 9, r 19, false, 8)),
   scalar 38 0x00093283 (.LOAD (0, r 18, r 5, false, 8)),
   ⟨42, .compressed 0x48e1, .C_LI (24, r 17), .ITYPE (24, r 0, r 17, .ADDI)⟩,
   scalar 44 0x0312e263 (.BTYPE (36, r 17, r 5, .BLTU)),
   ⟨48, .compressed 0x12a1, .C_ADDI (-24, r 5), .ITYPE (-24, r 5, r 5, .ADDI)⟩,
   scalar 50 0x0132ef63 (.BTYPE (30, r 19, r 5, .BLTU)),
   ⟨54, .compressed 0x4361, .C_LI (24, r 6), .ITYPE (24, r 0, r 6, .ADDI)⟩,
   scalar 56 0x00693423 (.STORE (8, r 6, r 18, 8)),
   scalar 60 0x01393823 (.STORE (16, r 19, r 18, 8)),
   scalar 64 0x01890513 (.ITYPE (24, r 18, r 10, .ADDI)),
   scalar 68 0x0c048593 (.ITYPE (192, r 9, r 11, .ADDI)),
   move 72 0x864e (r 12) (r 19),
   scalar 74 0xe86ff0ef (.JAL (-2426, r 1)),
   ⟨78, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   loadSite 80 0x6082 0 (r 1), loadSite 82 0x6422 1 (r 8), loadSite 84 0x64c2 2 (r 9),
   loadSite 86 0x6962 3 (r 18), loadSite 88 0x7982 4 (r 19), loadSite 90 0x7a22 5 (r 20),
   loadSite 92 0x7ac2 6 (r 21), loadSite 94 0x7b62 7 (r 22), loadSite 96 0x6b86 8 (r 23),
   loadSite 98 0x6c26 9 (r 24), loadSite 100 0x6cc6 10 (r 25), loadSite 102 0x6d66 11 (r 26),
   loadSite 104 0x7d86 12 (r 27),
   ⟨106, .compressed 0x6165, .C_ADDI16SP 7, .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨108, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def execute (i : instruction) : SailM ExecutionResult :=
  match Discv5.Action.RISCV64.expand i with
  | some (.ExecuteAs scalar) => executeScalar scalar
  | _ => executeScalar i

def copyPC (base : Address) : Address := base - 2352#64

end Discv5.LocalRecord.RISCV64
