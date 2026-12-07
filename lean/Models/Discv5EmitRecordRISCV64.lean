import Models.Discv5ActionRISCV64
import Reference.Discv5EmitRecord

noncomputable section

namespace Discv5.EmitRecord.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding)
open Discv5.Bucket.RISCV64 (loadSite storeSite executeScalar)
open Discv5.Action.RISCV64 (move scalar)

private abbrev r : BitVec 5 → regidx := .Regidx

def image : List UInt8 :=
  [0x59, 0x71, 0x06, 0xe0, 0x22, 0xe4, 0x26, 0xe8, 0x4a, 0xec, 0x4e, 0xf0, 0x52, 0xf4,
   0x56, 0xf8, 0x5a, 0xfc, 0xde, 0xe0, 0xe2, 0xe4, 0xe6, 0xe8, 0xea, 0xec, 0xee, 0xf0,
   0x2a, 0x8d, 0x83, 0x34, 0x8d, 0x00, 0x03, 0xb9, 0x84, 0x0b, 0x13, 0x06, 0xf9, 0x01,
   0x61, 0x9a, 0x95, 0x45, 0xef, 0xf0, 0x2f, 0xa2, 0x09, 0xc9, 0x23, 0x38, 0x25, 0x01,
   0x61, 0x05, 0x93, 0x85, 0x04, 0x0c, 0x4a, 0x86, 0xef, 0xd0, 0x1f, 0xc5, 0x82, 0x60,
   0x22, 0x64, 0xc2, 0x64, 0x62, 0x69, 0x82, 0x79, 0x22, 0x7a, 0xc2, 0x7a, 0x62, 0x7b,
   0x86, 0x6b, 0x26, 0x6c, 0xc6, 0x6c, 0x66, 0x6d, 0x86, 0x7d, 0x65, 0x61, 0x82, 0x80]

def sites : List Site :=
  [⟨0, .compressed 0x7159, .C_ADDI16SP (-7), .ITYPE (-112, r 2, r 2, .ADDI)⟩,
   storeSite 2 0xe006 0 (r 1), storeSite 4 0xe422 1 (r 8), storeSite 6 0xe826 2 (r 9),
   storeSite 8 0xec4a 3 (r 18), storeSite 10 0xf04e 4 (r 19), storeSite 12 0xf452 5 (r 20),
   storeSite 14 0xf856 6 (r 21), storeSite 16 0xfc5a 7 (r 22), storeSite 18 0xe0de 8 (r 23),
   storeSite 20 0xe4e2 9 (r 24), storeSite 22 0xe8e6 10 (r 25), storeSite 24 0xecea 11 (r 26),
   storeSite 26 0xf0ee 12 (r 27), move 28 0x8d2a (r 26) (r 10),
   scalar 30 0x008d3483 (.LOAD (8, r 26, r 9, false, 8)),
   scalar 34 0x0b84b903 (.LOAD (184, r 9, r 18, false, 8)),
   scalar 38 0x01f90613 (.ITYPE (31, r 18, r 12, .ADDI)),
   ⟨42, .compressed 0x9a61, .C_ANDI (-8, .Cregidx 4), .ITYPE (-8, r 12, r 12, .ANDI)⟩,
   ⟨44, .compressed 0x4595, .C_LI (5, r 11), .ITYPE (5, r 0, r 11, .ADDI)⟩,
   scalar 46 0xa22ff0ef (.JAL (-3550, r 1)),
   ⟨50, .compressed 0xc909, .C_BEQZ (9, .Cregidx 2), .BTYPE (18, r 0, r 10, .BEQ)⟩,
   scalar 52 0x01253823 (.STORE (16, r 18, r 10, 8)),
   ⟨56, .compressed 0x0561, .C_ADDI (24, r 10), .ITYPE (24, r 10, r 10, .ADDI)⟩,
   scalar 58 0x0c048593 (.ITYPE (192, r 9, r 11, .ADDI)),
   move 62 0x864a (r 12) (r 18), scalar 64 0xc51fd0ef (.JAL (-9136, r 1)),
   loadSite 68 0x6082 0 (r 1), loadSite 70 0x6422 1 (r 8), loadSite 72 0x64c2 2 (r 9),
   loadSite 74 0x6962 3 (r 18), loadSite 76 0x7982 4 (r 19), loadSite 78 0x7a22 5 (r 20),
   loadSite 80 0x7ac2 6 (r 21), loadSite 82 0x7b62 7 (r 22), loadSite 84 0x6b86 8 (r 23),
   loadSite 86 0x6c26 9 (r 24), loadSite 88 0x6cc6 10 (r 25), loadSite 90 0x6d66 11 (r 26),
   loadSite 92 0x7d86 12 (r 27),
   ⟨94, .compressed 0x6165, .C_ADDI16SP 7, .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨96, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def expand : instruction → Option ExecutionResult
  | .C_ANDI (imm, dst) => some (execute_C_ANDI imm dst)
  | .C_BEQZ (imm, src) => some (execute_C_BEQZ imm src)
  | ins => Discv5.Action.RISCV64.expand ins

def execute (i : instruction) : SailM ExecutionResult :=
  match expand i with
  | some (.ExecuteAs scalar) => executeScalar scalar
  | _ => executeScalar i

def actionPC (base : Address) : Address := base - 3504#64
def copyPC (base : Address) : Address := base - 9072#64
def actionResume (base : Address) : Address := base + 50#64
def copyResume (base : Address) : Address := base + 68#64

end Discv5.EmitRecord.RISCV64
