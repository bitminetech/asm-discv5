import Models.Discv5BucketRISCV64
import Reference.Discv5LookupDistances

noncomputable section

namespace Discv5.LookupDistances.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding granulesAt)
open Discv5.Bucket.RISCV64 (storeSite loadSite)

def image : List UInt8 :=
  [0x59, 0x71, 0x06, 0xe0, 0x22, 0xe4, 0x26, 0xe8, 0x4a, 0xec, 0x4e, 0xf0,
   0x52, 0xf4, 0x56, 0xf8, 0x5a, 0xfc, 0xde, 0xe0, 0xe2, 0xe4, 0xe6, 0xe8,
   0xea, 0xec, 0xee, 0xf0, 0xef, 0xd0, 0x4f, 0xf3, 0xaa, 0x84, 0x2a, 0x89,
   0x85, 0x49, 0x05, 0x4a, 0x8d, 0x48, 0x63, 0xff, 0x19, 0x03, 0xb3, 0x82,
   0x44, 0x01, 0x93, 0x08, 0x00, 0x10, 0x63, 0xe9, 0x58, 0x00, 0x13, 0x93,
   0x49, 0x00, 0xb3, 0x92, 0x62, 0x00, 0x33, 0x69, 0x59, 0x00, 0x85, 0x09,
   0x8d, 0x48, 0x63, 0xff, 0x19, 0x01, 0xb3, 0x82, 0x44, 0x41, 0x63, 0x59,
   0x50, 0x00, 0x13, 0x93, 0x49, 0x00, 0xb3, 0x92, 0x62, 0x00, 0x33, 0x69,
   0x59, 0x00, 0x85, 0x09, 0x05, 0x0a, 0xc9, 0xb7, 0x4a, 0x85, 0xce, 0x85,
   0x82, 0x60, 0x22, 0x64, 0xc2, 0x64, 0x62, 0x69, 0x82, 0x79, 0x22, 0x7a,
   0xc2, 0x7a, 0x62, 0x7b, 0x86, 0x6b, 0x26, 0x6c, 0xc6, 0x6c, 0x66, 0x6d,
   0x86, 0x7d, 0x65, 0x61, 0x82, 0x80]

private abbrev r : BitVec 5 → regidx := .Regidx

def baseSite (pc : Nat) (word : BitVec 32) (insn : instruction) : Site :=
  ⟨pc, .base word, insn, insn⟩

def moveSite (pc : Nat) (word : BitVec 16) (dst src : regidx) : Site :=
  ⟨pc, .compressed word, .C_MV (dst, src), .RTYPE (src, r 0, dst, .ADD)⟩

def liSite (pc : Nat) (word : BitVec 16) (imm : BitVec 6) (dst : regidx) : Site :=
  ⟨pc, .compressed word, .C_LI (imm, dst), .ITYPE (sign_extend imm, r 0, dst, .ADDI)⟩

def addOneSite (pc : Nat) (word : BitVec 16) (dst : regidx) : Site :=
  ⟨pc, .compressed word, .C_ADDI (1, dst), .ITYPE (1, dst, dst, .ADDI)⟩

def sites : List Site :=
  [⟨0, .compressed 0x7159, .C_ADDI16SP (-7), .ITYPE (-112, r 2, r 2, .ADDI)⟩,
   storeSite 2 0xe006 0 (r 1), storeSite 4 0xe422 1 (r 8), storeSite 6 0xe826 2 (r 9),
   storeSite 8 0xec4a 3 (r 18), storeSite 10 0xf04e 4 (r 19), storeSite 12 0xf452 5 (r 20),
   storeSite 14 0xf856 6 (r 21), storeSite 16 0xfc5a 7 (r 22), storeSite 18 0xe0de 8 (r 23),
   storeSite 20 0xe4e2 9 (r 24), storeSite 22 0xe8e6 10 (r 25), storeSite 24 0xecea 11 (r 26),
   storeSite 26 0xf0ee 12 (r 27),
   baseSite 28 0xf34fd0ef (.JAL (-10444, r 1)),
   moveSite 32 0x84aa (r 9) (r 10),
   moveSite 34 0x892a (r 18) (r 10),
   liSite 36 0x4985 1 (r 19),
   liSite 38 0x4a05 1 (r 20),
   liSite 40 0x488d 3 (r 17),
   baseSite 42 0x0319ff63 (.BTYPE (62, r 17, r 19, .BGEU)),
   baseSite 46 0x014482b3 (.RTYPE (r 20, r 9, r 5, .ADD)),
   baseSite 50 0x10000893 (.ITYPE (256, r 0, r 17, .ADDI)),
   baseSite 54 0x0058e963 (.BTYPE (18, r 5, r 17, .BLTU)),
   baseSite 58 0x00499313 (.SHIFTIOP (4, r 19, r 6, .SLLI)),
   baseSite 62 0x006292b3 (.RTYPE (r 6, r 5, r 5, .SLL)),
   baseSite 66 0x00596933 (.RTYPE (r 5, r 18, r 18, .OR)),
   addOneSite 70 0x0985 (r 19),
   liSite 72 0x488d 3 (r 17),
   baseSite 74 0x0119ff63 (.BTYPE (30, r 17, r 19, .BGEU)),
   baseSite 78 0x414482b3 (.RTYPE (r 20, r 9, r 5, .SUB)),
   baseSite 82 0x00505963 (.BTYPE (18, r 5, r 0, .BGE)),
   baseSite 86 0x00499313 (.SHIFTIOP (4, r 19, r 6, .SLLI)),
   baseSite 90 0x006292b3 (.RTYPE (r 6, r 5, r 5, .SLL)),
   baseSite 94 0x00596933 (.RTYPE (r 5, r 18, r 18, .OR)),
   addOneSite 98 0x0985 (r 19),
   addOneSite 100 0x0a05 (r 20),
   ⟨102, .compressed 0xb7c9, .C_J (-31), .JAL (-62, r 0)⟩,
   moveSite 104 0x854a (r 10) (r 18),
   moveSite 106 0x85ce (r 11) (r 19),
   loadSite 108 0x6082 0 (r 1), loadSite 110 0x6422 1 (r 8), loadSite 112 0x64c2 2 (r 9),
   loadSite 114 0x6962 3 (r 18), loadSite 116 0x7982 4 (r 19), loadSite 118 0x7a22 5 (r 20),
   loadSite 120 0x7ac2 6 (r 21), loadSite 122 0x7b62 7 (r 22), loadSite 124 0x6b86 8 (r 23),
   loadSite 126 0x6c26 9 (r 24), loadSite 128 0x6cc6 10 (r 25), loadSite 130 0x6d66 11 (r 26),
   loadSite 132 0x7d86 12 (r 27),
   ⟨134, .compressed 0x6165, .C_ADDI16SP 7, .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨136, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def executeScalar : instruction → SailM ExecutionResult
  | .RTYPE (rs2, rs1, rd, op) => execute_RTYPE rs2 rs1 rd op
  | .SHIFTIOP (imm, rs1, rd, op) => execute_SHIFTIOP imm rs1 rd op
  | i => Discv5.Bucket.RISCV64.executeScalar i

def execute (i : instruction) : SailM ExecutionResult :=
  match Discv5.Bucket.RISCV64.expand i with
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
def target (base : Address) : Address := base - 10416#64
def resume (base : Address) : Address := base + 32#64
def calleeCode (base : Address) : Region := Discv5.LogDistance.RISCV64.textRegion (target base)

def stackPointer (s : Machine) : Address := Discv5.Bucket.RISCV64.stackPointer s
def stack (s : Machine) : Region := Discv5.Bucket.RISCV64.stack s
def targetId (s : Machine) : Region := ⟨Discv5.LogDistance.RISCV64.pointer s, 32⟩
def remoteId (s : Machine) : Region := ⟨Discv5.LogDistance.RISCV64.rightPointer s, 32⟩

abbrev Access := Discv5.Bucket.RISCV64.Access
abbrev observe := Discv5.Bucket.RISCV64.observe

end Discv5.LookupDistances.RISCV64
