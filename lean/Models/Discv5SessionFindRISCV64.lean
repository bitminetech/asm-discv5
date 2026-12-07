import Models.Discv5BucketRISCV64
import Models.Discv5SessionFindImage
import Requirements.Discv5ByteEqualRISCV64
import Models.RISCV64RAMFrame
import Reference.Discv5SessionFind

noncomputable section

namespace Discv5.SessionFind.RISCV64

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
   moveSite 32 0x8932 (r 18) (r 12),
   ⟨34, .base 0x008d3283, .LOAD (8, r 26, r 5, false, 8), .LOAD (8, r 26, r 5, false, 8)⟩,
   ⟨38, .base 0x000318b7, .UTYPE (0x31, r 17, .LUI), .UTYPE (0x31, r 17, .LUI)⟩,
   ⟨42, .base 0xdb088893, .ITYPE (-592, r 17, r 17, .ADDI), .ITYPE (-592, r 17, r 17, .ADDI)⟩,
   ⟨46, .base 0x011289b3, .RTYPE (r 17, r 5, r 19, .ADD), .RTYPE (r 17, r 5, r 19, .ADD)⟩,
   ⟨50, .base 0x10000a13, .ITYPE (256, r 0, r 20, .ADDI), .ITYPE (256, r 0, r 20, .ADDI)⟩,
   ⟨54, .base 0x0409b283, .LOAD (64, r 19, r 5, false, 8), .LOAD (64, r 19, r 5, false, 8)⟩,
   ⟨58, .base 0x02028363, .BTYPE (38, r 0, r 5, .BEQ), .BTYPE (38, r 0, r 5, .BEQ)⟩,
   moveSite 62 0x854e (r 10) (r 19),
   moveSite 64 0x85a6 (r 11) (r 9),
   ⟨66, .base 0x02000613, .ITYPE (32, r 0, r 12, .ADDI), .ITYPE (32, r 0, r 12, .ADDI)⟩,
   ⟨70, .base 0x8bbfe0ef, .JAL (-5958, r 1), .JAL (-5958, r 1)⟩,
   ⟨74, .compressed 0xc919, .C_BEQZ (11, c 2), .BTYPE (22, r 0, r 10, .BEQ)⟩,
   ⟨76, .base 0x02098513, .ITYPE (32, r 19, r 10, .ADDI), .ITYPE (32, r 19, r 10, .ADDI)⟩,
   moveSite 80 0x85ca (r 11) (r 18),
   ⟨82, .base 0x02000613, .ITYPE (32, r 0, r 12, .ADDI), .ITYPE (32, r 0, r 12, .ADDI)⟩,
   ⟨86, .base 0x8abfe0ef, .JAL (-5974, r 1), .JAL (-5974, r 1)⟩,
   ⟨90, .compressed 0xc119, .C_BEQZ (3, c 2), .BTYPE (6, r 0, r 10, .BEQ)⟩,
   moveSite 92 0x854e (r 10) (r 19),
   ⟨94, .compressed 0xa039, .C_J 7, .JAL (14, r 0)⟩,
   ⟨96, .base 0x07098993, .ITYPE (112, r 19, r 19, .ADDI), .ITYPE (112, r 19, r 19, .ADDI)⟩,
   ⟨100, .compressed 0x1a7d, .C_ADDI (-1, r 20), .ITYPE (-1, r 20, r 20, .ADDI)⟩,
   ⟨102, .base 0xfc0a18e3, .BTYPE (-48, r 0, r 20, .BNE), .BTYPE (-48, r 0, r 20, .BNE)⟩,
   ⟨106, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   loadSite 108 0x6082 0 (r 1), loadSite 110 0x6422 1 (r 8), loadSite 112 0x64c2 2 (r 9),
   loadSite 114 0x6962 3 (r 18), loadSite 116 0x7982 4 (r 19), loadSite 118 0x7a22 5 (r 20),
   loadSite 120 0x7ac2 6 (r 21), loadSite 122 0x7b62 7 (r 22), loadSite 124 0x6b86 8 (r 23),
   loadSite 126 0x6c26 9 (r 24), loadSite 128 0x6cc6 10 (r 25), loadSite 130 0x6d66 11 (r 26),
   loadSite 132 0x7d86 12 (r 27),
   ⟨134, .compressed 0x6165, .C_ADDI16SP 7, .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨136, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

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

def callerCode (base : Address) : Region := ⟨base, 140⟩
def target (base : Address) : Address := base - 5888#64
def compareSite (ep : Bool) : Fin 55 := if ep then 32 else 27
def afterCompare (ep : Bool) : Fin 55 := if ep then 33 else 28
def resume (base : Address) (ep : Bool) : Address := base + (if ep then 90#64 else 74#64)
def displacement (ep : Bool) : BitVec 21 := if ep then -5974 else -5958
def fieldOffset (ep : Bool) : Address := if ep then 32#64 else 0#64
def calleeCode (base : Address) : Region := ⟨target base, Discv5.Model.ByteEqual.RISCV64.executableExtent⟩

def stackPointer (s : Machine) : Address := (s.regs.get? .x2).getD 0
def stack (s : Machine) : Region := ⟨stackPointer s - 112#64, 112⟩
def scratch (s : Machine) : Address := (s.regs.get? .x10).getD 0
def needle (s : Machine) : Address := (s.regs.get? .x11).getD 0
def endpoint (s : Machine) : Address := (s.regs.get? .x12).getD 0
def peer (s : Machine) (ep : Bool) : Address := if ep then endpoint s else needle s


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

end Discv5.SessionFind.RISCV64
