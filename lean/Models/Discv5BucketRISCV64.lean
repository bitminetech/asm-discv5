import Requirements.Discv5LogDistanceRISCV64
import Models.RISCV64RAMFrame
import Reference.Discv5Bucket

noncomputable section

namespace Discv5.Bucket.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding granulesAt)

def image : List UInt8 :=
  [0x59, 0x71, 0x06, 0xe0, 0x22, 0xe4, 0x26, 0xe8, 0x4a, 0xec, 0x4e, 0xf0,
   0x52, 0xf4, 0x56, 0xf8, 0x5a, 0xfc, 0xde, 0xe0, 0xe2, 0xe4, 0xe6, 0xe8,
   0xea, 0xec, 0xee, 0xf0, 0x13, 0x05, 0x85, 0x04, 0xef, 0xe0, 0x0f, 0xdc,
   0x93, 0x02, 0x00, 0x0f, 0x63, 0xf5, 0xa2, 0x00, 0x13, 0x05, 0x05, 0xf1,
   0x11, 0xa0, 0x01, 0x45, 0x82, 0x60, 0x22, 0x64, 0xc2, 0x64, 0x62, 0x69,
   0x82, 0x79, 0x22, 0x7a, 0xc2, 0x7a, 0x62, 0x7b, 0x86, 0x6b, 0x26, 0x6c,
   0xc6, 0x6c, 0x66, 0x6d, 0x86, 0x7d, 0x65, 0x61, 0x82, 0x80]

private abbrev r : BitVec 5 → regidx := .Regidx

def storeSite (pc : Nat) (word : BitVec 16) (slot : BitVec 6) (register : regidx) : Site :=
  ⟨pc, .compressed word, .C_SDSP (slot, register), .STORE ((slot.zeroExtend 12) <<< 3, register, r 2, 8)⟩

def loadSite (pc : Nat) (word : BitVec 16) (slot : BitVec 6) (register : regidx) : Site :=
  ⟨pc, .compressed word, .C_LDSP (slot, register), .LOAD ((slot.zeroExtend 12) <<< 3, r 2, register, false, 8)⟩

def sites : List Site :=
  [⟨0, .compressed 0x7159, .C_ADDI16SP (-7), .ITYPE (-112, r 2, r 2, .ADDI)⟩,
   storeSite 2 0xe006 0 (r 1), storeSite 4 0xe422 1 (r 8), storeSite 6 0xe826 2 (r 9),
   storeSite 8 0xec4a 3 (r 18), storeSite 10 0xf04e 4 (r 19), storeSite 12 0xf452 5 (r 20),
   storeSite 14 0xf856 6 (r 21), storeSite 16 0xfc5a 7 (r 22), storeSite 18 0xe0de 8 (r 23),
   storeSite 20 0xe4e2 9 (r 24), storeSite 22 0xe8e6 10 (r 25), storeSite 24 0xecea 11 (r 26),
   storeSite 26 0xf0ee 12 (r 27),
   ⟨28, .base 0x04850513, .ITYPE (72, r 10, r 10, .ADDI), .ITYPE (72, r 10, r 10, .ADDI)⟩,
   ⟨32, .base 0xdc0fe0ef, .JAL (-6720, r 1), .JAL (-6720, r 1)⟩,
   ⟨36, .base 0x0f000293, .ITYPE (240, r 0, r 5, .ADDI), .ITYPE (240, r 0, r 5, .ADDI)⟩,
   ⟨40, .base 0x00a2f563, .BTYPE (10, r 10, r 5, .BGEU), .BTYPE (10, r 10, r 5, .BGEU)⟩,
   ⟨44, .base 0xf1050513, .ITYPE (-240, r 10, r 10, .ADDI), .ITYPE (-240, r 10, r 10, .ADDI)⟩,
   ⟨48, .compressed 0xa011, .C_J 2, .JAL (4, r 0)⟩,
   ⟨50, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   loadSite 52 0x6082 0 (r 1), loadSite 54 0x6422 1 (r 8), loadSite 56 0x64c2 2 (r 9),
   loadSite 58 0x6962 3 (r 18), loadSite 60 0x7982 4 (r 19), loadSite 62 0x7a22 5 (r 20),
   loadSite 64 0x7ac2 6 (r 21), loadSite 66 0x7b62 7 (r 22), loadSite 68 0x6b86 8 (r 23),
   loadSite 70 0x6c26 9 (r 24), loadSite 72 0x6cc6 10 (r 25), loadSite 74 0x6d66 11 (r 26),
   loadSite 76 0x7d86 12 (r 27),
   ⟨78, .compressed 0x6165, .C_ADDI16SP 7, .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨80, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def expand : instruction → Option ExecutionResult
  | .C_ADDI16SP value => some (execute_C_ADDI16SP value)
  | .C_SDSP (offset, register) => some (execute_C_SDSP offset register)
  | .C_LDSP (offset, register) => some (execute_C_LDSP offset register)
  | .C_J offset => some (execute_C_J offset)
  | i => Discv5.LogDistance.RISCV64.expand i

def executeScalar : instruction → SailM ExecutionResult
  | .STORE (imm, rs2, rs1, width) => execute_STORE imm rs2 rs1 width
  | i => Discv5.LogDistance.RISCV64.executeScalar i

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
def target (base : Address) : Address := base - 6688#64
def resume (base : Address) : Address := base + 36#64
def calleeCode (base : Address) : Region := Discv5.LogDistance.RISCV64.textRegion (target base)

def stackPointer (s : Machine) : Address := (s.regs.get? .x2).getD 0
def stack (s : Machine) : Region := ⟨stackPointer s - 112#64, 112⟩
def localId (s : Machine) : Region := ⟨Discv5.LogDistance.RISCV64.pointer s + 72#64, 32⟩
def candidateId (s : Machine) : Region := ⟨Discv5.LogDistance.RISCV64.rightPointer s, 32⟩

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

end Discv5.Bucket.RISCV64
