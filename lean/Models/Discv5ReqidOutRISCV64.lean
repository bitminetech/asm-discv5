import Models.Discv5BucketRISCV64
import Models.Discv5ReqidOutImage
import Requirements.Discv5RLPBytesRISCV64
import Models.RISCV64RAMFrame
import Reference.Discv5ReqidOut

noncomputable section

namespace Discv5.ReqidOut.RISCV64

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
   moveSite 28 0x8d2a (r 26) (r 10),
   ⟨30, .compressed 0x688d, .C_LUI (3, r 17), .UTYPE (3, r 17, .LUI)⟩,
   ⟨32, .base 0xb0888893, .ITYPE (-1272, r 17, r 17, .ADDI), .ITYPE (-1272, r 17, r 17, .ADDI)⟩,
   ⟨36, .base 0x011d0533, .RTYPE (r 17, r 26, r 10, .ADD), .RTYPE (r 17, r 26, r 10, .ADD)⟩,
   ⟨40, .base 0x040d0593, .ITYPE (64, r 26, r 11, .ADDI), .ITYPE (64, r 26, r 11, .ADDI)⟩,
   ⟨44, .base 0x048d3603, .LOAD (72, r 26, r 12, false, 8), .LOAD (72, r 26, r 12, false, 8)⟩,
   ⟨48, .base 0xb70fd0ef, .JAL (-11408, r 1), .JAL (-11408, r 1)⟩,
   loadSite 52 0x6082 0 (r 1), loadSite 54 0x6422 1 (r 8), loadSite 56 0x64c2 2 (r 9),
   loadSite 58 0x6962 3 (r 18), loadSite 60 0x7982 4 (r 19), loadSite 62 0x7a22 5 (r 20),
   loadSite 64 0x7ac2 6 (r 21), loadSite 66 0x7b62 7 (r 22), loadSite 68 0x6b86 8 (r 23),
   loadSite 70 0x6c26 9 (r 24), loadSite 72 0x6cc6 10 (r 25), loadSite 74 0x6d66 11 (r 26),
   loadSite 76 0x7d86 12 (r 27),
   ⟨78, .compressed 0x6165, .C_ADDI16SP 7, .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨80, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def expand : instruction → Option ExecutionResult
  | .C_LUI (imm, dst) => some (execute_C_LUI imm dst)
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

def callerCode (base : Address) : Region := ⟨base, 84⟩
def target (base : Address) : Address := base - 0x2c60#64
def resume (base : Address) : Address := base + 52
def calleeCode (base : Address) : Region := RLPBytes.RISCV64.textRegion (target base)

def stackPointer (s : Machine) : Address := (s.regs.get? .x2).getD 0
def stack (s : Machine) : Region := ⟨stackPointer s - 112#64, 112⟩
def scratch (s : Machine) : Address := (s.regs.get? .x10).getD 0

def source (s : Machine) : Address := scratch s + BitVec.ofNat 64 sourceOffset
def destination (s : Machine) : Address := scratch s + BitVec.ofNat 64 destinationOffset
def lengthAddress (s : Machine) : Address := scratch s + BitVec.ofNat 64 lengthOffset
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

end Discv5.ReqidOut.RISCV64
