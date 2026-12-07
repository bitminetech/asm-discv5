import Models.Discv5BucketRISCV64
import Reference.Discv5Action

noncomputable section

namespace Discv5.Action.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding granulesAt)
open Discv5.Bucket.RISCV64 (loadSite storeSite)

private abbrev r : BitVec 5 → regidx := .Regidx

def move (pc : Nat) (word : BitVec 16) (dst src : regidx) : Site :=
  ⟨pc, .compressed word, .C_MV (dst, src), .RTYPE (src, r 0, dst, .ADD)⟩

def cadd (pc : Nat) (word : BitVec 16) (dst src : regidx) : Site :=
  ⟨pc, .compressed word, .C_ADD (dst, src), .RTYPE (src, dst, dst, .ADD)⟩

def scalar (pc : Nat) (word : BitVec 32) (ins : instruction) : Site := ⟨pc, .base word, ins, ins⟩

def sites : List Site :=
  [⟨0, .compressed 0x7159, .C_ADDI16SP (-7), .ITYPE (-112, r 2, r 2, .ADDI)⟩,
   storeSite 2 0xe006 0 (r 1), storeSite 4 0xe422 1 (r 8), storeSite 6 0xe826 2 (r 9),
   storeSite 8 0xec4a 3 (r 18), storeSite 10 0xf04e 4 (r 19), storeSite 12 0xf452 5 (r 20),
   storeSite 14 0xf856 6 (r 21), storeSite 16 0xfc5a 7 (r 22), storeSite 18 0xe0de 8 (r 23),
   storeSite 20 0xe4e2 9 (r 24), storeSite 22 0xe8e6 10 (r 25), storeSite 24 0xecea 11 (r 26),
   storeSite 26 0xf0ee 12 (r 27), move 28 0x8d2a (r 26) (r 10), move 30 0x84ae (r 9) (r 11),
   move 32 0x8932 (r 18) (r 12), scalar 34 0x010d3983 (.LOAD (16, r 26, r 19, false, 8)),
   scalar 38 0x0109b283 (.LOAD (16, r 19, r 5, false, 8)), scalar 42 0x0009b303 (.LOAD (0, r 19, r 6, false, 8)),
   ⟨46, .compressed 0x1321, .C_ADDI (-24, r 6), .ITYPE (-24, r 6, r 6, .ADDI)⟩,
   scalar 48 0x40530333 (.RTYPE (r 5, r 6, r 6, .SUB)),
   ⟨52, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   scalar 54 0x03236163 (.BTYPE (34, r 18, r 6, .BLTU)), scalar 58 0x01898a13 (.ITYPE (24, r 19, r 20, .ADDI)),
   cadd 62 0x9a16 (r 20) (r 5), cadd 64 0x92ca (r 5) (r 18), scalar 66 0x0059b823 (.STORE (16, r 5, r 19, 8)),
   move 70 0x8552 (r 10) (r 20), move 72 0x85ca (r 11) (r 18), scalar 74 0xa17fe0ef (.JAL (-5610, r 1)),
   scalar 78 0x012a3023 (.STORE (0, r 18, r 20, 8)), scalar 82 0x009a3423 (.STORE (8, r 9, r 20, 8)),
   move 86 0x8552 (r 10) (r 20),
   loadSite 88 0x6082 0 (r 1), loadSite 90 0x6422 1 (r 8), loadSite 92 0x64c2 2 (r 9),
   loadSite 94 0x6962 3 (r 18), loadSite 96 0x7982 4 (r 19), loadSite 98 0x7a22 5 (r 20),
   loadSite 100 0x7ac2 6 (r 21), loadSite 102 0x7b62 7 (r 22), loadSite 104 0x6b86 8 (r 23),
   loadSite 106 0x6c26 9 (r 24), loadSite 108 0x6cc6 10 (r 25), loadSite 110 0x6d66 11 (r 26),
   loadSite 112 0x7d86 12 (r 27),
   ⟨114, .compressed 0x6165, .C_ADDI16SP 7, .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨116, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def expand : instruction → Option ExecutionResult
  | .C_ADDI (imm, dst) => some (execute_C_ADDI imm dst)
  | .C_ADD (dst, src) => some (execute_C_ADD dst src)
  | i => Discv5.Bucket.RISCV64.expand i

def image : List UInt8 := (sites.flatMap (·.encoding.bytes)).map UInt8.ofBitVec

def execute (i : instruction) : SailM ExecutionResult :=
  match expand i with
  | some (.ExecuteAs scalar) => Discv5.Bucket.RISCV64.executeScalar scalar
  | _ => Discv5.Bucket.RISCV64.executeScalar i

def retireDecoded (width : Nat) (i : instruction) : SailM Bool := do
  let pc ← get_arch_pc ()
  set_next_pc (pc + BitVec.ofNat 64 width)
  match ← execute i with
  | .Retire_Success () =>
    tick_pc ()
    pure true
  | _ => pure false

def callerCode (base : Address) : Region := ⟨base, 120⟩
def target (base : Address) : Address := base - 5536#64
def resume (base : Address) : Address := base + 78#64
def returnPath (base : Address) : Address := base + 88#64

end Discv5.Action.RISCV64
