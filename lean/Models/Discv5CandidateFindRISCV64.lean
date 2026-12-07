import Models.Discv5BucketRISCV64
import Models.Discv5CandidateFindImage
import Requirements.Discv5ByteEqualRISCV64
import Models.RISCV64RAMFrame
import Reference.Discv5CandidateFind

noncomputable section

namespace Discv5.CandidateFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding granulesAt)

abbrev image : List UInt8 := Image.riscv64Bytes

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def moveSite (pc : Nat) (word : BitVec 16) (dst src : regidx) : Site :=
  ⟨pc, .compressed word, .C_MV (dst, src), .RTYPE (src, r 0, dst, .ADD)⟩

def lowProduct : mul_op := ⟨.Low, .Signed, .Signed⟩

open Discv5.Bucket.RISCV64 (storeSite loadSite)

def sites : List Site :=
  [⟨0, .compressed 0x7159, .C_ADDI16SP (-7), .ITYPE (-112, r 2, r 2, .ADDI)⟩,
   storeSite 2 0xe006 0 (r 1), storeSite 4 0xe422 1 (r 8), storeSite 6 0xe826 2 (r 9),
   storeSite 8 0xec4a 3 (r 18), storeSite 10 0xf04e 4 (r 19), storeSite 12 0xf452 5 (r 20),
   storeSite 14 0xf856 6 (r 21), storeSite 16 0xfc5a 7 (r 22), storeSite 18 0xe0de 8 (r 23),
   storeSite 20 0xe4e2 9 (r 24), storeSite 22 0xe8e6 10 (r 25), storeSite 24 0xecea 11 (r 26),
   storeSite 26 0xf0ee 12 (r 27),
   moveSite 28 0x84aa (r 9) (r 10), moveSite 30 0x892e (r 18) (r 11),
   ⟨32, .compressed 0x4981, .C_LI (0, r 19), .ITYPE (0, r 0, r 19, .ADDI)⟩,
   ⟨34, .base 0x0304b283, .LOAD (48, r 9, r 5, false, 8), .LOAD (48, r 9, r 5, false, 8)⟩,
   ⟨38, .base 0x0259f463, .BTYPE (40, r 5, r 19, .BGEU), .BTYPE (40, r 5, r 19, .BGEU)⟩,
   ⟨42, .base 0x07000893, .ITYPE (112, r 0, r 17, .ADDI), .ITYPE (112, r 0, r 17, .ADDI)⟩,
   ⟨46, .base 0x03198a33, .MUL (r 17, r 19, r 20, lowProduct), .MUL (r 17, r 19, r 20, lowProduct)⟩,
   ⟨50, .compressed 0x9a26, .C_ADD (r 20, r 9), .RTYPE (r 9, r 20, r 20, .ADD)⟩,
   ⟨52, .base 0x038a0a13, .ITYPE (56, r 20, r 20, .ADDI), .ITYPE (56, r 20, r 20, .ADDI)⟩,
   moveSite 56 0x8552 (r 10) (r 20), moveSite 58 0x85ca (r 11) (r 18),
   ⟨60, .base 0x02000613, .ITYPE (32, r 0, r 12, .ADDI), .ITYPE (32, r 0, r 12, .ADDI)⟩,
   ⟨64, .base 0x881fd0ef, .JAL (-10112, r 1), .JAL (-10112, r 1)⟩,
   ⟨68, .compressed 0xe119, .C_BNEZ (3, c 2), .BTYPE (6, r 0, r 10, .BNE)⟩,
   ⟨70, .compressed 0x0985, .C_ADDI (1, r 19), .ITYPE (1, r 19, r 19, .ADDI)⟩,
   ⟨72, .compressed 0xbfe9, .C_J (-19), .JAL (-38, r 0)⟩,
   moveSite 74 0x8552 (r 10) (r 20),
   ⟨76, .compressed 0xa011, .C_J 2, .JAL (4, r 0)⟩,
   ⟨78, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   loadSite 80 0x6082 0 (r 1), loadSite 82 0x6422 1 (r 8), loadSite 84 0x64c2 2 (r 9),
   loadSite 86 0x6962 3 (r 18), loadSite 88 0x7982 4 (r 19), loadSite 90 0x7a22 5 (r 20),
   loadSite 92 0x7ac2 6 (r 21), loadSite 94 0x7b62 7 (r 22), loadSite 96 0x6b86 8 (r 23),
   loadSite 98 0x6c26 9 (r 24), loadSite 100 0x6cc6 10 (r 25), loadSite 102 0x6d66 11 (r 26),
   loadSite 104 0x7d86 12 (r 27),
   ⟨106, .compressed 0x6165, .C_ADDI16SP 7, .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨108, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def expand : instruction → Option ExecutionResult
  | .C_ADD (dst, src) => some (execute_C_ADD dst src)
  | .C_BNEZ (imm, src) => some (execute_C_BNEZ imm src)
  | i => Discv5.Bucket.RISCV64.expand i

def executeScalar : instruction → SailM ExecutionResult
  | .MUL (rs2, rs1, dst, op) => execute_MUL rs2 rs1 dst op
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

def callerCode (base : Address) : Region := ⟨base, 112⟩
def target (base : Address) : Address := base - 10048#64
def resume (base : Address) : Address := base + 68#64
def calleeCode (base : Address) : Region := ⟨target base, Discv5.Model.ByteEqual.RISCV64.executableExtent⟩

def stackPointer (s : Machine) : Address := (s.regs.get? .x2).getD 0
def stack (s : Machine) : Region := ⟨stackPointer s - 112#64, 112⟩
def lookup (s : Machine) : Address := (s.regs.get? .x10).getD 0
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

end Discv5.CandidateFind.RISCV64
