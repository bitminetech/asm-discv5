import Models.Discv5RequestMessageRISCV64Image
import Models.Discv5MsgFinishRISCV64
import Models.Discv5StoreBERISCV64
import Models.Discv5RLPUIntRISCV64
import Reference.Discv5RequestMessage

noncomputable section

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine Site Encoding granulesAt)
open Discv5.Bucket.RISCV64 (storeSite loadSite)
open MsgFinish.RISCV64 (moveSite scalarSite)

abbrev image : List UInt8 := Image.riscv64

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def sites : List Site :=
  [⟨0, .compressed 0x7159, .C_ADDI16SP (-7), .ITYPE (-112, r 2, r 2, .ADDI)⟩,
   storeSite 2 0xe006 0 (r 1), storeSite 4 0xe422 1 (r 8), storeSite 6 0xe826 2 (r 9),
   storeSite 8 0xec4a 3 (r 18), storeSite 10 0xf04e 4 (r 19), storeSite 12 0xf452 5 (r 20),
   storeSite 14 0xf856 6 (r 21), storeSite 16 0xfc5a 7 (r 22), storeSite 18 0xe0de 8 (r 23),
   storeSite 20 0xe4e2 9 (r 24), storeSite 22 0xe8e6 10 (r 25), storeSite 24 0xecea 11 (r 26),
   storeSite 26 0xf0ee 12 (r 27),
   moveSite 28 0x8d2a (r 26) (r 10),
   moveSite 30 0x84ae (r 9) (r 11),
   ⟨32, .compressed 0x688d, .C_LUI (3, r 17), .UTYPE (3, r 17, .LUI)⟩,
   scalarSite 34 0xb0888893 (.ITYPE (-1272, r 17, r 17, .ADDI)),
   scalarSite 38 0x011d0933 (.RTYPE (r 17, r 26, r 18, .ADD)),
   scalarSite 42 0x08800293 (.ITYPE (136, r 0, r 5, .ADDI)),
   scalarSite 46 0x00590023 (.STORE (0, r 5, r 18, 1)),
   scalarSite 50 0x00190513 (.ITYPE (1, r 18, r 10, .ADDI)),
   ⟨54, .compressed 0x74ac, .C_LD (13, c 1, c 3), .LOAD (104, r 9, r 11, false, 8)⟩,
   ⟨56, .compressed 0x4621, .C_LI (8, r 12), .ITYPE (8, r 0, r 12, .ADDI)⟩,
   scalarSite 58 0xbb7fd0ef (.JAL (-9290, r 1)),
   ⟨62, .compressed 0x0925, .C_ADDI (9, r 18), .ITYPE (9, r 18, r 18, .ADDI)⟩,
   scalarSite 64 0x07d4c283 (.LOAD (125, r 9, r 5, true, 1)),
   ⟨68, .compressed 0x4885, .C_LI (1, r 17), .ITYPE (1, r 0, r 17, .ADDI)⟩,
   scalarSite 70 0x01129c63 (.BTYPE (24, r 17, r 5, .BNE)),
   moveSite 74 0x854a (r 10) (r 18),
   scalarSite 76 0x008d3283 (.LOAD (8, r 26, r 5, false, 8)),
   scalarSite 80 0x0682b583 (.LOAD (104, r 5, r 11, false, 8)),
   scalarSite 84 0xc7dfd0ef (.JAL (-9092, r 1)),
   moveSite 88 0x862a (r 12) (r 10),
   ⟨90, .compressed 0x4585, .C_LI (1, r 11), .ITYPE (1, r 0, r 11, .ADDI)⟩,
   ⟨92, .compressed 0xa81d, .C_J (27), .JAL (54, r 0)⟩,
   moveSite 94 0x89ca (r 19) (r 18),
   ⟨96, .compressed 0x0905, .C_ADDI (1, r 18), .ITYPE (1, r 18, r 18, .ADDI)⟩,
   ⟨98, .compressed 0x4a01, .C_LI (0, r 20), .ITYPE (0, r 0, r 20, .ADDI)⟩,
   scalarSite 100 0x0884c283 (.LOAD (136, r 9, r 5, true, 1)),
   scalarSite 104 0x005a7d63 (.BTYPE (26, r 5, r 20, .BGEU)),
   scalarSite 108 0x001a1293 (.SHIFTIOP (1, r 20, r 5, .SLLI)),
   ⟨112, .compressed 0x92a6, .C_ADD (r 5, r 9), .RTYPE (r 9, r 5, r 5, .ADD)⟩,
   scalarSite 114 0x08c2d583 (.LOAD (140, r 5, r 11, true, 2)),
   moveSite 118 0x854a (r 10) (r 18),
   scalarSite 120 0xc59fd0ef (.JAL (-9128, r 1)),
   moveSite 124 0x892a (r 18) (r 10),
   ⟨126, .compressed 0x0a05, .C_ADDI (1, r 20), .ITYPE (1, r 20, r 20, .ADDI)⟩,
   ⟨128, .compressed 0xb7d5, .C_J (-14), .JAL (-28, r 0)⟩,
   scalarSite 130 0x413902b3 (.RTYPE (r 19, r 18, r 5, .SUB)),
   scalarSite 134 0x0bf28293 (.ITYPE (191, r 5, r 5, .ADDI)),
   scalarSite 138 0x00598023 (.STORE (0, r 5, r 19, 1)),
   moveSite 142 0x864a (r 12) (r 18),
   ⟨144, .compressed 0x458d, .C_LI (3, r 11), .ITYPE (3, r 0, r 11, .ADDI)⟩,
   moveSite 146 0x856a (r 10) (r 26),
   scalarSite 148 0xa6dff0ef (.JAL (-1428, r 1)),
   loadSite 152 0x6082 0 (r 1), loadSite 154 0x6422 1 (r 8), loadSite 156 0x64c2 2 (r 9),
   loadSite 158 0x6962 3 (r 18), loadSite 160 0x7982 4 (r 19), loadSite 162 0x7a22 5 (r 20),
   loadSite 164 0x7ac2 6 (r 21), loadSite 166 0x7b62 7 (r 22), loadSite 168 0x6b86 8 (r 23),
   loadSite 170 0x6c26 9 (r 24), loadSite 172 0x6cc6 10 (r 25), loadSite 174 0x6d66 11 (r 26),
   loadSite 176 0x7d86 12 (r 27),
   ⟨178, .compressed 0x6165, .C_ADDI16SP 7, .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨180, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def expand : instruction → Option ExecutionResult
  | .C_LD (imm, src, dst) => some (execute_C_LD imm src dst)
  | .C_ADD (dst, src) => some (execute_C_ADD dst src)
  | i => MsgFinish.RISCV64.expand i

abbrev executeScalar := MsgFinish.RISCV64.executeScalar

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

/-- Sail's aligned return fetch includes a trailing halfword, which is outside
the instruction image and has no effect on decoding the compressed return. -/
def callerCode (base : Address) : Region := ⟨base, 184⟩
def storeTarget (base : Address) : Address := base - 9232#64
def uintTarget (base : Address) : Address := base - 9008#64
def finishTarget (base : Address) : Address := base - 1280#64

end Discv5.RequestMessage.RISCV64
