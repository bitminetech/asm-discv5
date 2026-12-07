import Models.Discv5BucketRISCV64
import Models.Discv5MsgFinishRISCV64Image
import Requirements.Discv5RLPHeaderRISCV64
import Requirements.Discv5CopyRISCV64
import Models.RISCV64RAMFrame
import Reference.Discv5MsgFinish

noncomputable section

namespace Discv5.MsgFinish.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding granulesAt)

abbrev image : List UInt8 := Image.riscv64

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def moveSite (pc : Nat) (word : BitVec 16) (dst src : regidx) : Site :=
  ⟨pc, .compressed word, .C_MV (dst, src), .RTYPE (src, r 0, dst, .ADD)⟩

open Discv5.Bucket.RISCV64 (storeSite loadSite)

def scalarSite (pc : Nat) (word : BitVec 32) (i : instruction) : Site :=
  ⟨pc, .base word, i, i⟩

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
   scalarSite 38 0x011d02b3 (.RTYPE (r 17, r 26, r 5, .ADD)),
   scalarSite 42 0x40560933 (.RTYPE (r 5, r 12, r 18, .SUB)),
   ⟨46, .compressed 0x6885, .C_LUI (1, r 17), .UTYPE (1, r 17, .LUI)⟩,
   scalarSite 48 0x56088893 (.ITYPE (1376, r 17, r 17, .ADDI)),
   scalarSite 52 0x011d09b3 (.RTYPE (r 17, r 26, r 19, .ADD)),
   scalarSite 56 0x0009b823 (.STORE (16, r 0, r 19, 8)),
   scalarSite 60 0x51800893 (.ITYPE (1304, r 0, r 17, .ADDI)),
   scalarSite 64 0x0119b023 (.STORE (0, r 17, r 19, 8)),
   ⟨68, .compressed 0x48e1, .C_LI (24, r 17), .ITYPE (24, r 0, r 17, .ADDI)⟩,
   scalarSite 70 0x0119b423 (.STORE (8, r 17, r 19, 8)),
   scalarSite 74 0x01898513 (.ITYPE (24, r 19, r 10, .ADDI)),
   scalarSite 78 0x00950023 (.STORE (0, r 9, r 10, 1)),
   ⟨82, .compressed 0x0505, .C_ADDI (1, r 10), .ITYPE (1, r 10, r 10, .ADDI)⟩,
   moveSite 84 0x85ca (r 11) (r 18),
   scalarSite 86 0x0c000613 (.ITYPE (192, r 0, r 12, .ADDI)),
   scalarSite 90 0x8b6fe0ef (.JAL (-8010, r 1)),
   ⟨94, .compressed 0x688d, .C_LUI (3, r 17), .UTYPE (3, r 17, .LUI)⟩,
   scalarSite 96 0xb0888893 (.ITYPE (-1272, r 17, r 17, .ADDI)),
   scalarSite 100 0x011d05b3 (.RTYPE (r 17, r 26, r 11, .ADD)),
   moveSite 104 0x864a (r 12) (r 18),
   scalarSite 106 0xfc7fd0ef (.JAL (-8250, r 1)),
   scalarSite 110 0x01898293 (.ITYPE (24, r 19, r 5, .ADDI)),
   scalarSite 114 0x405502b3 (.RTYPE (r 5, r 10, r 5, .SUB)),
   scalarSite 118 0x0059b823 (.STORE (16, r 5, r 19, 8)),
   loadSite 122 0x6082 0 (r 1), loadSite 124 0x6422 1 (r 8), loadSite 126 0x64c2 2 (r 9),
   loadSite 128 0x6962 3 (r 18), loadSite 130 0x7982 4 (r 19), loadSite 132 0x7a22 5 (r 20),
   loadSite 134 0x7ac2 6 (r 21), loadSite 136 0x7b62 7 (r 22), loadSite 138 0x6b86 8 (r 23),
   loadSite 140 0x6c26 9 (r 24), loadSite 142 0x6cc6 10 (r 25), loadSite 144 0x6d66 11 (r 26),
   loadSite 146 0x7d86 12 (r 27),
   ⟨148, .compressed 0x6165, .C_ADDI16SP 7, .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨150, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def expand : instruction → Option ExecutionResult
  | .C_LUI (imm, dst) => some (execute_C_LUI imm dst)
  | .C_LI (imm, dst) => some (execute_C_LI imm dst)
  | .C_ADDI (imm, dst) => some (execute_C_ADDI imm dst)
  | i => Discv5.Bucket.RISCV64.expand i

def executeScalar : instruction → SailM ExecutionResult
  | .UTYPE (imm, dest, kind) => execute_UTYPE imm dest kind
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

def callerCode (base : Address) : Region := ⟨base, 152⟩
def headerTarget (base : Address) : Address := base - 7920#64
def copyTarget (base : Address) : Address := base - 8144#64
def afterHeader (base : Address) : Address := base + 94
def afterCopy (base : Address) : Address := base + 110

def stackPointer (s : Machine) : Address := (s.regs.get? .x2).getD 0
def stack (s : Machine) : Region := ⟨stackPointer s - 112#64, 112⟩
def scratch (s : Machine) : Address := (s.regs.get? .x10).getD 0
def kind (s : Machine) : Address := (s.regs.get? .x11).getD 0
def source (s : Machine) : Address := scratch s + BitVec.ofNat 64 payloadOffset
def destination (s : Machine) : Address := scratch s + BitVec.ofNat 64 messageOffset
def length (s : Machine) : Address := (s.regs.get? .x12).getD 0 - source s

structure Access where
  pc : Address
  granules : List (Address × Nat)
  read : Option (Address × Nat)
  write : Option (Address × Nat)

def observe (before : Address) (site : Site) (address : Address) : Access :=
  ⟨before, granulesAt before site.encoding,
    match site.scalar with
    | .LOAD (_, _, _, _, length) => some (address, length)
    | _ => none,
    match site.scalar with
    | .STORE (_, _, _, length) => some (address, length)
    | _ => none⟩

end Discv5.MsgFinish.RISCV64
