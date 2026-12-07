import Models.Discv5BucketRISCV64
import Models.Discv5OwnedKeyImage
import Requirements.Discv5ByteEqualRISCV64
import Models.RISCV64RAMFrame
import Reference.Discv5OwnedKey

noncomputable section

namespace Discv5.OwnedKey.RISCV64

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
   moveSite 28 0x84aa (r 9) (r 10), moveSite 30 0x892e (r 18) (r 11),
   ⟨32, .base 0x00000997, .UTYPE (0, r 19, .AUIPC), .UTYPE (0, r 19, .AUIPC)⟩,
   ⟨36, .base 0x05298993, .ITYPE (82, r 19, r 19, .ADDI), .ITYPE (82, r 19, r 19, .ADDI)⟩,
   ⟨40, .compressed 0x4a19, .C_LI (6, r 20), .ITYPE (6, r 0, r 20, .ADDI)⟩,
   ⟨42, .base 0x0019c283, .LOAD (1, r 19, r 5, true, 1), .LOAD (1, r 19, r 5, true, 1)⟩,
   ⟨46, .base 0x01229e63, .BTYPE (28, r 18, r 5, .BNE), .BTYPE (28, r 18, r 5, .BNE)⟩,
   ⟨50, .base 0x0009c283, .LOAD (0, r 19, r 5, true, 1), .LOAD (0, r 19, r 5, true, 1)⟩,
   ⟨54, .base 0xffffd597, .UTYPE (-3, r 11, .AUIPC), .UTYPE (-3, r 11, .AUIPC)⟩,
   ⟨58, .base 0x9da58593, .ITYPE (-1574, r 11, r 11, .ADDI), .ITYPE (-1574, r 11, r 11, .ADDI)⟩,
   ⟨62, .compressed 0x9596, .C_ADD (r 11, r 5), .RTYPE (r 5, r 11, r 11, .ADD)⟩,
   moveSite 64 0x8526 (r 10) (r 9), moveSite 66 0x864a (r 12) (r 18),
   ⟨68, .base 0xa6cfc0ef, .JAL (-15764, r 1), .JAL (-15764, r 1)⟩,
   ⟨72, .compressed 0xe511, .C_BNEZ (6, c 2), .BTYPE (12, r 0, r 10, .BNE)⟩,
   ⟨74, .compressed 0x0989, .C_ADDI (2, r 19), .ITYPE (2, r 19, r 19, .ADDI)⟩,
   ⟨76, .compressed 0x1a7d, .C_ADDI (-1, r 20), .ITYPE (-1, r 20, r 20, .ADDI)⟩,
   ⟨78, .base 0xfc0a1ee3, .BTYPE (-36, r 0, r 20, .BNE), .BTYPE (-36, r 0, r 20, .BNE)⟩,
   ⟨82, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   loadSite 84 0x6082 0 (r 1), loadSite 86 0x6422 1 (r 8), loadSite 88 0x64c2 2 (r 9),
   loadSite 90 0x6962 3 (r 18), loadSite 92 0x7982 4 (r 19), loadSite 94 0x7a22 5 (r 20),
   loadSite 96 0x7ac2 6 (r 21), loadSite 98 0x7b62 7 (r 22), loadSite 100 0x6b86 8 (r 23),
   loadSite 102 0x6c26 9 (r 24), loadSite 104 0x6cc6 10 (r 25), loadSite 106 0x6d66 11 (r 26),
   loadSite 108 0x7d86 12 (r 27),
   ⟨110, .compressed 0x6165, .C_ADDI16SP 7, .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨112, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def expand : instruction → Option ExecutionResult
  | .C_ADD (dst, src) => some (execute_C_ADD dst src)
  | .C_BNEZ (imm, src) => some (execute_C_BNEZ imm src)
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

def callerCode (base : Address) : Region := ⟨base, 116⟩
def target (base : Address) : Address := base - 0x3d50#64
def resume (base : Address) : Address := base + 72
def calleeCode (base : Address) : Region := ⟨target base, Discv5.Model.ByteEqual.RISCV64.executableExtent⟩

def metadataSlice : Int × List UInt8 := (114, Image.metadata)
def namesSlice : Int × List UInt8 := (-13808, Image.names)

def slice (base : Address) (binding : Int × List UInt8) : Region :=
  ⟨base + BitVec.ofInt 64 binding.1, binding.2.length⟩

def metadata (base : Address) : Region := slice base metadataSlice
def names (base : Address) : Region := slice base namesSlice

def stackPointer (s : Machine) : Address := (s.regs.get? .x2).getD 0
def stack (s : Machine) : Region := ⟨stackPointer s - 112#64, 112⟩
def key (s : Machine) : Address := (s.regs.get? .x10).getD 0
def keyLength (s : Machine) : Address := (s.regs.get? .x11).getD 0
def compared (s : Machine) : Bool := [2#64, 3, 4, 9].contains (keyLength s)
def input (s : Machine) : Region := ⟨key s, if compared s then (keyLength s).toNat else 0⟩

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

end Discv5.OwnedKey.RISCV64
