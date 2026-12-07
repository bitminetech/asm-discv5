import Models.Discv5BucketRISCV64
import Models.Discv5ChallengeFindImage
import Requirements.Discv5ByteEqualRISCV64
import Models.RISCV64RAMFrame
import Reference.Discv5ChallengeFind

noncomputable section

namespace Discv5.ChallengeFind.RISCV64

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
   moveSite 30 0x84ae (r 9) (r 11),
   moveSite 32 0x8932 (r 18) (r 12),
   moveSite 34 0x89b6 (r 19) (r 13),
   ⟨36, .base 0x018d3b83, .LOAD (24, r 26, r 23, false, 8), .LOAD (24, r 26, r 23, false, 8)⟩,
   ⟨40, .compressed 0x0b85, .C_ADDI (1, r 23), .ITYPE (1, r 23, r 23, .ADDI)⟩,
   ⟨42, .base 0x008d3283, .LOAD (8, r 26, r 5, false, 8), .LOAD (8, r 26, r 5, false, 8)⟩,
   ⟨46, .base 0x000388b7, .UTYPE (56, r 17, .LUI), .UTYPE (56, r 17, .LUI)⟩,
   ⟨50, .base 0xdb088893, .ITYPE ((-592), r 17, r 17, .ADDI), .ITYPE ((-592), r 17, r 17, .ADDI)⟩,
   ⟨54, .base 0x01128a33, .RTYPE (r 17, r 5, r 20, .ADD), .RTYPE (r 17, r 5, r 20, .ADD)⟩,
   ⟨58, .compressed 0x4b01, .C_LI (0, r 22), .ITYPE (0, r 0, r 22, .ADDI)⟩,
   ⟨60, .base 0x02000a93, .ITYPE (32, r 0, r 21, .ADDI), .ITYPE (32, r 0, r 21, .ADDI)⟩,
   ⟨64, .base 0x040a3283, .LOAD (64, r 20, r 5, false, 8), .LOAD (64, r 20, r 5, false, 8)⟩,
   ⟨68, .base 0x04028663, .BTYPE (76, r 0, r 5, .BEQ), .BTYPE (76, r 0, r 5, .BEQ)⟩,
   ⟨72, .base 0x3e828313, .ITYPE (1000, r 5, r 6, .ADDI), .ITYPE (1000, r 5, r 6, .ADDI)⟩,
   ⟨76, .base 0x006be563, .BTYPE (10, r 6, r 23, .BLTU), .BTYPE (10, r 6, r 23, .BLTU)⟩,
   ⟨80, .base 0x040a3023, .STORE (64, r 0, r 20, 8), .STORE (64, r 0, r 20, 8)⟩,
   ⟨84, .compressed 0xa835, .C_J 30, .JAL (60, r 0)⟩,
   moveSite 86 0x8552 (r 10) (r 20),
   moveSite 88 0x85a6 (r 11) (r 9),
   ⟨90, .base 0x02000613, .ITYPE (32, r 0, r 12, .ADDI), .ITYPE (32, r 0, r 12, .ADDI)⟩,
   ⟨94, .base 0xf42fe0ef, .JAL ((-6334), r 1), .JAL ((-6334), r 1)⟩,
   ⟨98, .compressed 0xc919, .C_BEQZ (11, c 2), .BTYPE (22, r 0, r 10, .BEQ)⟩,
   ⟨100, .base 0x020a0513, .ITYPE (32, r 20, r 10, .ADDI), .ITYPE (32, r 20, r 10, .ADDI)⟩,
   moveSite 104 0x85ca (r 11) (r 18),
   ⟨106, .base 0x02000613, .ITYPE (32, r 0, r 12, .ADDI), .ITYPE (32, r 0, r 12, .ADDI)⟩,
   ⟨110, .base 0xf32fe0ef, .JAL ((-6350), r 1), .JAL ((-6350), r 1)⟩,
   ⟨114, .compressed 0xc119, .C_BEQZ (3, c 2), .BTYPE (6, r 0, r 10, .BEQ)⟩,
   moveSite 116 0x8552 (r 10) (r 20),
   ⟨118, .compressed 0xa82d, .C_J 29, .JAL (58, r 0)⟩,
   ⟨120, .base 0x000b0a63, .BTYPE (20, r 0, r 22, .BEQ), .BTYPE (20, r 0, r 22, .BEQ)⟩,
   ⟨124, .base 0x040b3303, .LOAD (64, r 22, r 6, false, 8), .LOAD (64, r 22, r 6, false, 8)⟩,
   ⟨128, .base 0x00030f63, .BTYPE (30, r 0, r 6, .BEQ), .BTYPE (30, r 0, r 6, .BEQ)⟩,
   ⟨132, .base 0x040a3283, .LOAD (64, r 20, r 5, false, 8), .LOAD (64, r 20, r 5, false, 8)⟩,
   ⟨136, .base 0x0062fb63, .BTYPE (22, r 6, r 5, .BGEU), .BTYPE (22, r 6, r 5, .BGEU)⟩,
   moveSite 140 0x8b52 (r 22) (r 20),
   ⟨142, .compressed 0xa801, .C_J 8, .JAL (16, r 0)⟩,
   ⟨144, .base 0x000b0663, .BTYPE (12, r 0, r 22, .BEQ), .BTYPE (12, r 0, r 22, .BEQ)⟩,
   ⟨148, .base 0x040b3303, .LOAD (64, r 22, r 6, false, 8), .LOAD (64, r 22, r 6, false, 8)⟩,
   ⟨152, .base 0x00030363, .BTYPE (6, r 0, r 6, .BEQ), .BTYPE (6, r 0, r 6, .BEQ)⟩,
   moveSite 156 0x8b52 (r 22) (r 20),
   ⟨158, .base 0x088a0a13, .ITYPE (136, r 20, r 20, .ADDI), .ITYPE (136, r 20, r 20, .ADDI)⟩,
   ⟨162, .compressed 0x1afd, .C_ADDI ((-1), r 21), .ITYPE ((-1), r 21, r 21, .ADDI)⟩,
   ⟨164, .base 0xf80a9ee3, .BTYPE ((-100), r 0, r 21, .BNE), .BTYPE ((-100), r 0, r 21, .BNE)⟩,
   ⟨168, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨170, .base 0x00098363, .BTYPE (6, r 0, r 19, .BEQ), .BTYPE (6, r 0, r 19, .BEQ)⟩,
   moveSite 174 0x855a (r 10) (r 22),
   loadSite 176 0x6082 0 (r 1),
   loadSite 178 0x6422 1 (r 8),
   loadSite 180 0x64c2 2 (r 9),
   loadSite 182 0x6962 3 (r 18),
   loadSite 184 0x7982 4 (r 19),
   loadSite 186 0x7a22 5 (r 20),
   loadSite 188 0x7ac2 6 (r 21),
   loadSite 190 0x7b62 7 (r 22),
   loadSite 192 0x6b86 8 (r 23),
   loadSite 194 0x6c26 9 (r 24),
   loadSite 196 0x6cc6 10 (r 25),
   loadSite 198 0x6d66 11 (r 26),
   loadSite 200 0x7d86 12 (r 27),
   ⟨202, .compressed 0x6165, .C_ADDI16SP 7, .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨204, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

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

def callerCode (base : Address) : Region := ⟨base, 208⟩
def target (base : Address) : Address := base - 6240#64
def compareSite (ep : Bool) : Fin 76 := if ep then 40 else 35
def afterCompare (ep : Bool) : Fin 76 := if ep then 41 else 36
def resume (base : Address) (ep : Bool) : Address := base + (if ep then 114#64 else 98#64)
def displacement (ep : Bool) : BitVec 21 := if ep then -6350 else -6334
def fieldOffset (ep : Bool) : Address := if ep then 32#64 else 0#64
def calleeCode (base : Address) : Region := ⟨target base, Discv5.Model.ByteEqual.RISCV64.executableExtent⟩

def stackPointer (s : Machine) : Address := (s.regs.get? .x2).getD 0
def stack (s : Machine) : Region := ⟨stackPointer s - 112#64, 112⟩
def scratch (s : Machine) : Address := (s.regs.get? .x10).getD 0
def needle (s : Machine) : Address := (s.regs.get? .x11).getD 0
def endpoint (s : Machine) : Address := (s.regs.get? .x12).getD 0
def any (s : Machine) : Address := (s.regs.get? .x13).getD 0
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

end Discv5.ChallengeFind.RISCV64
