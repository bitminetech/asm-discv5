import Models.Discv5BucketRISCV64
import Models.Discv5NodeFindImage
import Requirements.Discv5ByteEqualRISCV64
import Models.RISCV64RAMFrame
import Reference.Discv5NodeFind

noncomputable section

namespace Discv5.NodeFind.RISCV64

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
   ⟨36, .compressed 0x6885, .C_LUI (1, r 17), .UTYPE (1, r 17, .LUI)⟩,
   ⟨38, .base 0x83088893, .ITYPE (-2000, r 17, r 17, .ADDI), .ITYPE (-2000, r 17, r 17, .ADDI)⟩,
   ⟨42, .base 0x01128933, .RTYPE (r 17, r 5, r 18, .ADD), .RTYPE (r 17, r 5, r 18, .ADD)⟩,
   ⟨46, .base 0x1ba00993, .ITYPE (442, r 0, r 19, .ADDI), .ITYPE (442, r 0, r 19, .ADDI)⟩,
   ⟨50, .base 0x06894283, .LOAD (104, r 18, r 5, true, 1), .LOAD (104, r 18, r 5, true, 1)⟩,
   ⟨54, .base 0x00028b63, .BTYPE (22, r 0, r 5, .BEQ), .BTYPE (22, r 0, r 5, .BEQ)⟩,
   moveSite 58 0x854a (r 10) (r 18),
   moveSite 60 0x85a6 (r 11) (r 9),
   ⟨62, .base 0x02000613, .ITYPE (32, r 0, r 12, .ADDI), .ITYPE (32, r 0, r 12, .ADDI)⟩,
   ⟨66, .base 0xd0efe0ef, .JAL (-6898, r 1), .JAL (-6898, r 1)⟩,
   ⟨70, .compressed 0xc119, .C_BEQZ (3, c 2), .BTYPE (6, r 0, r 10, .BEQ)⟩,
   moveSite 72 0x854a (r 10) (r 18),
   ⟨74, .compressed 0xa039, .C_J 7, .JAL (14, r 0)⟩,
   ⟨76, .base 0x1c090913, .ITYPE (448, r 18, r 18, .ADDI), .ITYPE (448, r 18, r 18, .ADDI)⟩,
   ⟨80, .compressed 0x19fd, .C_ADDI (-1, r 19), .ITYPE (-1, r 19, r 19, .ADDI)⟩,
   ⟨82, .base 0xfe0990e3, .BTYPE (-32, r 0, r 19, .BNE), .BTYPE (-32, r 0, r 19, .BNE)⟩,
   ⟨86, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   loadSite 88 0x6082 0 (r 1), loadSite 90 0x6422 1 (r 8), loadSite 92 0x64c2 2 (r 9),
   loadSite 94 0x6962 3 (r 18), loadSite 96 0x7982 4 (r 19), loadSite 98 0x7a22 5 (r 20),
   loadSite 100 0x7ac2 6 (r 21), loadSite 102 0x7b62 7 (r 22), loadSite 104 0x6b86 8 (r 23),
   loadSite 106 0x6c26 9 (r 24), loadSite 108 0x6cc6 10 (r 25), loadSite 110 0x6d66 11 (r 26),
   loadSite 112 0x7d86 12 (r 27),
   ⟨114, .compressed 0x6165, .C_ADDI16SP 7, .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨116, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def expand : instruction → Option ExecutionResult
  | .C_LUI (imm, dst) => some (execute_C_LUI imm dst)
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
def target (base : Address) : Address := base - 6832#64
def resume (base : Address) : Address := base + 70#64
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

end Discv5.NodeFind.RISCV64
