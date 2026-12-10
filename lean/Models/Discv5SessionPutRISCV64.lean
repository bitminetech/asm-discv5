import Models.Discv5SessionFindRISCV64
import Models.Discv5SessionPutRISCV64Image

noncomputable section

namespace Discv5.SessionPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (storeSite loadSite)
open Discv5.SessionFind.RISCV64 (moveSite executeScalar)

abbrev image : List UInt8 := Image.riscv64

private abbrev r : BitVec 5 → regidx := .Regidx

def scalarSite (pc : Nat) (word : BitVec 32) (instr : instruction) : Site :=
  ⟨pc, .base word, instr, instr⟩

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
   storeSite 20 0xecea 11 (r 26),
   storeSite 22 0xf0ee 12 (r 27),
   moveSite 24 0x8d2a (r 26) (r 10),
   moveSite 26 0x84ae (r 9) (r 11),
   moveSite 28 0x8932 (r 18) (r 12),
   moveSite 30 0x89b6 (r 19) (r 13),
   moveSite 32 0x8a3a (r 20) (r 14),
   scalarSite 34 0xf4fff0ef (.JAL (-178, r 1)),
   moveSite 38 0x8aaa (r 21) (r 10),
   scalarSite 40 0x020a9c63 (.BTYPE (56, r 0, r 21, .BNE)),
   scalarSite 44 0x008d3283 (.LOAD (8, r 26, r 5, false, 8)),
   scalarSite 48 0x000318b7 (.UTYPE (49, r 17, .LUI)),
   scalarSite 52 0xdb088893 (.ITYPE (-592, r 17, r 17, .ADDI)),
   scalarSite 56 0x01128ab3 (.RTYPE (r 17, r 5, r 21, .ADD)),
   moveSite 60 0x8bd6 (r 23) (r 21),
   scalarSite 62 0x10000b13 (.ITYPE (256, r 0, r 22, .ADDI)),
   scalarSite 66 0x040ab283 (.LOAD (64, r 21, r 5, false, 8)),
   scalarSite 70 0x00028d63 (.BTYPE (26, r 0, r 5, .BEQ)),
   scalarSite 74 0x040bb303 (.LOAD (64, r 23, r 6, false, 8)),
   scalarSite 78 0x0062f363 (.BTYPE (6, r 6, r 5, .BGEU)),
   moveSite 82 0x8bd6 (r 23) (r 21),
   scalarSite 84 0x070a8a93 (.ITYPE (112, r 21, r 21, .ADDI)),
   ⟨88, .compressed 0x1b7d, .C_ADDI (-1, r 22), .ITYPE (-1, r 22, r 22, .ADDI)⟩,
   scalarSite 90 0xfe0b14e3 (.BTYPE (-24, r 0, r 22, .BNE)),
   moveSite 94 0x8ade (r 21) (r 23),
   moveSite 96 0x8556 (r 10) (r 21),
   moveSite 98 0x85a6 (r 11) (r 9),
   scalarSite 100 0x02000613 (.ITYPE (32, r 0, r 12, .ADDI)),
   scalarSite 104 0xfd8fe0ef (.JAL (-6184, r 1)),
   scalarSite 108 0x020a8513 (.ITYPE (32, r 21, r 10, .ADDI)),
   moveSite 112 0x85ca (r 11) (r 18),
   scalarSite 114 0x02000613 (.ITYPE (32, r 0, r 12, .ADDI)),
   scalarSite 118 0xfcafe0ef (.JAL (-6198, r 1)),
   scalarSite 122 0x0009b283 (.LOAD (0, r 19, r 5, false, 8)),
   scalarSite 126 0x045ab423 (.STORE (72, r 5, r 21, 8)),
   scalarSite 130 0x0089b283 (.LOAD (8, r 19, r 5, false, 8)),
   scalarSite 134 0x045ab823 (.STORE (80, r 5, r 21, 8)),
   scalarSite 138 0x000a3283 (.LOAD (0, r 20, r 5, false, 8)),
   scalarSite 142 0x045abc23 (.STORE (88, r 5, r 21, 8)),
   scalarSite 146 0x008a3283 (.LOAD (8, r 20, r 5, false, 8)),
   scalarSite 150 0x065ab023 (.STORE (96, r 5, r 21, 8)),
   scalarSite 154 0x060ab423 (.STORE (104, r 0, r 21, 8)),
   scalarSite 158 0x018d3283 (.LOAD (24, r 26, r 5, false, 8)),
   ⟨162, .compressed 0x0285, .C_ADDI (1, r 5), .ITYPE (1, r 5, r 5, .ADDI)⟩,
   scalarSite 164 0x0012b313 (.ITYPE (1, r 5, r 6, .SLTIU)),
   scalarSite 168 0x406282b3 (.RTYPE (r 6, r 5, r 5, .SUB)),
   scalarSite 172 0x045ab023 (.STORE (64, r 5, r 21, 8)),
   moveSite 176 0x8556 (r 10) (r 21),
   loadSite 178 0x6082 0 (r 1),
   loadSite 180 0x6422 1 (r 8),
   loadSite 182 0x64c2 2 (r 9),
   loadSite 184 0x6962 3 (r 18),
   loadSite 186 0x7982 4 (r 19),
   loadSite 188 0x7a22 5 (r 20),
   loadSite 190 0x7ac2 6 (r 21),
   loadSite 192 0x7b62 7 (r 22),
   loadSite 194 0x6b86 8 (r 23),
   loadSite 196 0x6d66 11 (r 26),
   loadSite 198 0x7d86 12 (r 27),
   ⟨200, .compressed 0x6165, .C_ADDI16SP (7), .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨202, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def expand : instruction → Option ExecutionResult :=
  Discv5.SessionFind.RISCV64.expand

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

def callerCode (base : Address) : Region := ⟨base, 208⟩
def findTarget (base : Address) : Address := base - 144#64
def copyTarget (base : Address) : Address := base - 6080#64

def findResume (base : Address) : Address := base + 38#64
def firstCopyResume (base : Address) : Address := base + 108#64
def secondCopyResume (base : Address) : Address := base + 122#64

abbrev Access := Discv5.SessionFind.RISCV64.Access
abbrev observe := Discv5.SessionFind.RISCV64.observe

end Discv5.SessionPut.RISCV64
