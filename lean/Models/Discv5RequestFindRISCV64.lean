import Models.Discv5BucketRISCV64
import Models.Discv5RequestFindImage
import Requirements.Discv5ByteEqualRISCV64
import Models.RISCV64RAMFrame
import Reference.Discv5RequestFind

noncomputable section

namespace Discv5.RequestFind.RISCV64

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
   ⟨32, .base 0x008d3283, .LOAD (8, r 26, r 5, false, 8), .LOAD (8, r 26, r 5, false, 8)⟩,
   ⟨36, .base 0x000398b7, .UTYPE (0x39, r 17, .LUI), .UTYPE (0x39, r 17, .LUI)⟩,
   ⟨40, .base 0xeb088893, .ITYPE (-336, r 17, r 17, .ADDI), .ITYPE (-336, r 17, r 17, .ADDI)⟩,
   ⟨44, .base 0x01128933, .RTYPE (r 17, r 5, r 18, .ADD), .RTYPE (r 17, r 5, r 18, .ADD)⟩,
   ⟨48, .base 0x02000993, .ITYPE (32, r 0, r 19, .ADDI), .ITYPE (32, r 0, r 19, .ADDI)⟩,
   ⟨52, .base 0x07c94283, .LOAD (124, r 18, r 5, true, 1), .LOAD (124, r 18, r 5, true, 1)⟩,
   ⟨56, .base 0x00028b63, .BTYPE (22, r 0, r 5, .BEQ), .BTYPE (22, r 0, r 5, .BEQ)⟩,
   ⟨60, .base 0x07090513, .ITYPE (112, r 18, r 10, .ADDI), .ITYPE (112, r 18, r 10, .ADDI)⟩,
   moveSite 64 0x85a6 (r 11) (r 9),
   ⟨66, .compressed 0x4631, .C_LI (12, r 12), .ITYPE (12, r 0, r 12, .ADDI)⟩,
   ⟨68, .base 0xe8cfe0ef, .JAL (-6516, r 1), .JAL (-6516, r 1)⟩,
   ⟨72, .compressed 0xc119, .C_BEQZ (3, c 2), .BTYPE (6, r 0, r 10, .BEQ)⟩,
   moveSite 74 0x854a (r 10) (r 18),
   ⟨76, .compressed 0xa039, .C_J 7, .JAL (14, r 0)⟩,
   ⟨78, .base 0x09890913, .ITYPE (152, r 18, r 18, .ADDI), .ITYPE (152, r 18, r 18, .ADDI)⟩,
   ⟨82, .compressed 0x19fd, .C_ADDI (-1, r 19), .ITYPE (-1, r 19, r 19, .ADDI)⟩,
   ⟨84, .base 0xfe0990e3, .BTYPE (-32, r 0, r 19, .BNE), .BTYPE (-32, r 0, r 19, .BNE)⟩,
   ⟨88, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   loadSite 90 0x6082 0 (r 1), loadSite 92 0x6422 1 (r 8), loadSite 94 0x64c2 2 (r 9),
   loadSite 96 0x6962 3 (r 18), loadSite 98 0x7982 4 (r 19), loadSite 100 0x7a22 5 (r 20),
   loadSite 102 0x7ac2 6 (r 21), loadSite 104 0x7b62 7 (r 22), loadSite 106 0x6b86 8 (r 23),
   loadSite 108 0x6c26 9 (r 24), loadSite 110 0x6cc6 10 (r 25), loadSite 112 0x6d66 11 (r 26),
   loadSite 114 0x7d86 12 (r 27),
   ⟨116, .compressed 0x6165, .C_ADDI16SP 7, .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨118, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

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

def callerCode (base : Address) : Region := ⟨base, 120⟩
def target (base : Address) : Address := base - 6448#64
def resume (base : Address) : Address := base + 72#64
def calleeCode (base : Address) : Region := ⟨target base, Discv5.Model.ByteEqual.RISCV64.executableExtent⟩

def stackPointer (s : Machine) : Address := (s.regs.get? .x2).getD 0
def stack (s : Machine) : Region := ⟨stackPointer s - 112#64, 112⟩
def scratch (s : Machine) : Address := (s.regs.get? .x10).getD 0
def needle (s : Machine) : Address := (s.regs.get? .x11).getD 0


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

end Discv5.RequestFind.RISCV64
