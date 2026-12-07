import Models.Discv5BucketRISCV64
import Models.Discv5RequestMatchImage
import Requirements.Discv5ByteEqualRISCV64
import Models.RISCV64RAMFrame
import Reference.Discv5RequestMatch

noncomputable section

namespace Discv5.RequestMatch.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding granulesAt)

abbrev image : List UInt8 := Image.riscv64

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def moveSite (pc : Nat) (word : BitVec 16) (dst src : regidx) : Site :=
  ⟨pc, .compressed word, .C_MV (dst, src), .RTYPE (src, r 0, dst, .ADD)⟩

open Discv5.Bucket.RISCV64 (storeSite loadSite)

def sites : List Site :=
  [⟨0, .compressed 0x7159, .C_ADDI16SP (-7), .ITYPE (-112, r 2, r 2, .ADDI)⟩,
   storeSite 2 0xe006 0 (r 1), storeSite 4 0xe422 1 (r 8), storeSite 6 0xe826 2 (r 9),
   storeSite 8 0xec4a 3 (r 18), storeSite 10 0xf04e 4 (r 19), storeSite 12 0xf452 5 (r 20),
   storeSite 14 0xf856 6 (r 21), storeSite 16 0xfc5a 7 (r 22), storeSite 18 0xe0de 8 (r 23),
   storeSite 20 0xe4e2 9 (r 24), storeSite 22 0xe8e6 10 (r 25), storeSite 24 0xecea 11 (r 26),
   storeSite 26 0xf0ee 12 (r 27),
   moveSite 28 0x8d2a (r 26) (r 10), moveSite 30 0x84ae (r 9) (r 11),
   moveSite 32 0x8932 (r 18) (r 12), moveSite 34 0x89b6 (r 19) (r 13),
   ⟨36, .base 0x008d3283, .LOAD (8, r 26, r 5, false, 8), .LOAD (8, r 26, r 5, false, 8)⟩,
   ⟨40, .base 0x000398b7, .UTYPE (0x39, r 17, .LUI), .UTYPE (0x39, r 17, .LUI)⟩,
   ⟨44, .base 0xeb088893, .ITYPE (-336, r 17, r 17, .ADDI), .ITYPE (-336, r 17, r 17, .ADDI)⟩,
   ⟨48, .base 0x01128a33, .RTYPE (r 17, r 5, r 20, .ADD), .RTYPE (r 17, r 5, r 20, .ADD)⟩,
   ⟨52, .base 0x02000a93, .ITYPE (32, r 0, r 21, .ADDI), .ITYPE (32, r 0, r 21, .ADDI)⟩,
   ⟨56, .base 0x07ca4283, .LOAD (124, r 20, r 5, true, 1), .LOAD (124, r 20, r 5, true, 1)⟩,
   ⟨60, .base 0x02028c63, .BTYPE (56, r 0, r 5, .BEQ), .BTYPE (56, r 0, r 5, .BEQ)⟩,
   ⟨64, .base 0x07da4283, .LOAD (125, r 20, r 5, true, 1), .LOAD (125, r 20, r 5, true, 1)⟩,
   ⟨68, .base 0x03329863, .BTYPE (48, r 19, r 5, .BNE), .BTYPE (48, r 19, r 5, .BNE)⟩,
   ⟨72, .base 0x068a3283, .LOAD (104, r 20, r 5, false, 8), .LOAD (104, r 20, r 5, false, 8)⟩,
   ⟨76, .base 0x03229463, .BTYPE (40, r 18, r 5, .BNE), .BTYPE (40, r 18, r 5, .BNE)⟩,
   moveSite 80 0x8552 (r 10) (r 20), moveSite 82 0x85a6 (r 11) (r 9),
   ⟨84, .base 0x02000613, .ITYPE (32, r 0, r 12, .ADDI), .ITYPE (32, r 0, r 12, .ADDI)⟩,
   ⟨88, .base 0xdf8fe0ef, .JAL (-6664, r 1), .JAL (-6664, r 1)⟩,
   ⟨92, .compressed 0xcd01, .C_BEQZ (12, c 2), .BTYPE (24, r 0, r 10, .BEQ)⟩,
   ⟨94, .base 0x048a0513, .ITYPE (72, r 20, r 10, .ADDI), .ITYPE (72, r 20, r 10, .ADDI)⟩,
   ⟨98, .base 0x020d0593, .ITYPE (32, r 26, r 11, .ADDI), .ITYPE (32, r 26, r 11, .ADDI)⟩,
   ⟨102, .base 0x02000613, .ITYPE (32, r 0, r 12, .ADDI), .ITYPE (32, r 0, r 12, .ADDI)⟩,
   ⟨106, .base 0xde6fe0ef, .JAL (-6682, r 1), .JAL (-6682, r 1)⟩,
   ⟨110, .compressed 0xc119, .C_BEQZ (3, c 2), .BTYPE (6, r 0, r 10, .BEQ)⟩,
   moveSite 112 0x8552 (r 10) (r 20),
   ⟨114, .compressed 0xa039, .C_J 7, .JAL (14, r 0)⟩,
   ⟨116, .base 0x098a0a13, .ITYPE (152, r 20, r 20, .ADDI), .ITYPE (152, r 20, r 20, .ADDI)⟩,
   ⟨120, .compressed 0x1afd, .C_ADDI (-1, r 21), .ITYPE (-1, r 21, r 21, .ADDI)⟩,
   ⟨122, .base 0xfa0a9fe3, .BTYPE (-66, r 0, r 21, .BNE), .BTYPE (-66, r 0, r 21, .BNE)⟩,
   ⟨126, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   loadSite 128 0x6082 0 (r 1), loadSite 130 0x6422 1 (r 8), loadSite 132 0x64c2 2 (r 9),
   loadSite 134 0x6962 3 (r 18), loadSite 136 0x7982 4 (r 19), loadSite 138 0x7a22 5 (r 20),
   loadSite 140 0x7ac2 6 (r 21), loadSite 142 0x7b62 7 (r 22), loadSite 144 0x6b86 8 (r 23),
   loadSite 146 0x6c26 9 (r 24), loadSite 148 0x6cc6 10 (r 25), loadSite 150 0x6d66 11 (r 26),
   loadSite 152 0x7d86 12 (r 27),
   ⟨154, .compressed 0x6165, .C_ADDI16SP 7, .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨156, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def expand : instruction → Option ExecutionResult
  | .C_BEQZ (imm, src) => some (execute_C_BEQZ imm src)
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

def callerCode (base : Address) : Region := ⟨base, 160⟩
def target (base : Address) : Address := base - 6576#64
def resume (base : Address) (ep : Bool) : Address := base + if ep then 110#64 else 92#64
def calleeCode (base : Address) : Region := ⟨target base, Discv5.Model.ByteEqual.RISCV64.executableExtent⟩

def stackPointer (s : Machine) : Address := (s.regs.get? .x2).getD 0
def stack (s : Machine) : Region := ⟨stackPointer s - 112#64, 112⟩
def scratch (s : Machine) : Address := (s.regs.get? .x10).getD 0
def nodeId (s : Machine) : Address := (s.regs.get? .x11).getD 0
def endpoint (s : Machine) : Address := scratch s + 32#64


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

end Discv5.RequestMatch.RISCV64
