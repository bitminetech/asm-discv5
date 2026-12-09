import Models.Discv5EntrySetRISCV64Image
import Models.Discv5CandidateFindRISCV64
import Models.Discv5ActionRISCV64
import Reference.Discv5EntrySet

noncomputable section
namespace Discv5.EntrySet.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine Site Encoding)
open Discv5.Bucket.RISCV64 (loadSite storeSite)
open Discv5.Action.RISCV64 (move cadd scalar)
open Discv5.CandidateFind.RISCV64 (lowProduct executeScalar)
private abbrev r : BitVec 5 → regidx := .Regidx
def li (pc : Nat) (w : BitVec 16) (imm : BitVec 6) (dst : regidx) : Site :=
  ⟨pc,.compressed w,.C_LI (imm,dst),.ITYPE (imm.signExtend 12,r 0,dst,.ADDI)⟩
def addi (pc : Nat) (w : BitVec 16) (imm : BitVec 6) (dst : regidx) : Site :=
  ⟨pc,.compressed w,.C_ADDI (imm,dst),.ITYPE (imm.signExtend 12,dst,dst,.ADDI)⟩
def jump (pc : Nat) (w : BitVec 16) (imm : BitVec 11) : Site :=
  ⟨pc,.compressed w,.C_J imm,.JAL ((imm.signExtend 21) <<< 1,r 0)⟩

def sites : List Site :=
  [⟨0,.compressed 0x7159,.C_ADDI16SP (-7),.ITYPE (-112,r 2,r 2,.ADDI)⟩,
   storeSite 2 0xe006 0 (r 1), storeSite 4 0xe422 1 (r 8), storeSite 6 0xe826 2 (r 9),
   storeSite 8 0xec4a 3 (r 18), storeSite 10 0xf04e 4 (r 19), storeSite 12 0xf452 5 (r 20),
   storeSite 14 0xf856 6 (r 21), storeSite 16 0xfc5a 7 (r 22), storeSite 18 0xe0de 8 (r 23),
   storeSite 20 0xe4e2 9 (r 24), storeSite 22 0xe8e6 10 (r 25), storeSite 24 0xecea 11 (r 26),
   storeSite 26 0xf0ee 12 (r 27), move 28 0x84aa (r 9) (r 10), move 30 0x892e (r 18) (r 11),
   move 32 0x89b2 (r 19) (r 12), move 34 0x8a36 (r 20) (r 13), move 36 0x8aba (r 21) (r 14),
   scalar 38 0x1f04bb83 (.LOAD (496,r 9,r 23,false,8)), li 42 0x4b01 0 (r 22),
   scalar 44 0x057b7463 (.BTYPE (72,r 23,r 22,.BGEU)),
   scalar 48 0x06000293 (.ITYPE (96,r 0,r 5,.ADDI)),
   scalar 52 0x025b02b3 (.MUL (r 5,r 22,r 5,lowProduct)),
   scalar 56 0x1f848313 (.ITYPE (504,r 9,r 6,.ADDI)), cadd 60 0x9316 (r 6) (r 5),
   scalar 62 0x00034383 (.LOAD (0,r 6,r 7,true,1)),
   scalar 66 0x00830e13 (.ITYPE (8,r 6,r 28,.ADDI)), li 70 0x4e81 0 (r 29),
   scalar 72 0x027ef263 (.BTYPE (36,r 7,r 29,.BGEU)),
   scalar 76 0x033ef863 (.BTYPE (48,r 19,r 29,.BGEU)),
   scalar 80 0x01de0f33 (.RTYPE (r 29,r 28,r 30,.ADD)),
   scalar 84 0x000f4f03 (.LOAD (0,r 30,r 30,true,1)),
   scalar 88 0x01d90fb3 (.RTYPE (r 29,r 18,r 31,.ADD)),
   scalar 92 0x000fcf83 (.LOAD (0,r 31,r 31,true,1)),
   scalar 96 0x01ff6863 (.BTYPE (16,r 31,r 30,.BLTU)),
   scalar 100 0x01efec63 (.BTYPE (24,r 30,r 31,.BLTU)),
   addi 104 0x0e85 1 (r 29), jump 106 0xbff9 (-17),
   scalar 108 0x05338063 (.BTYPE (64,r 19,r 7,.BEQ)),
   addi 112 0x0b05 1 (r 22), jump 114 0xbf6d (-35), li 116 0x48c1 16 (r 17),
   scalar 118 0x071bf463 (.BTYPE (104,r 17,r 23,.BGEU)), jump 122 0xa035 22,
   li 124 0x48c1 16 (r 17), scalar 126 0x071bf063 (.BTYPE (96,r 17,r 23,.BGEU)),
   move 130 0x8c5e (r 24) (r 23), scalar 132 0x038b7163 (.BTYPE (34,r 24,r 22,.BGEU)),
   scalar 136 0x06000293 (.ITYPE (96,r 0,r 5,.ADDI)),
   scalar 140 0x025c02b3 (.MUL (r 5,r 24,r 5,lowProduct)),
   scalar 144 0x1f848513 (.ITYPE (504,r 9,r 10,.ADDI)), cadd 148 0x9516 (r 10) (r 5),
   scalar 150 0xfa050593 (.ITYPE (-96,r 10,r 11,.ADDI)),
   scalar 154 0x06000613 (.ITYPE (96,r 0,r 12,.ADDI)), scalar 158 0xdf3fe0ef (.JAL (-4622,r 1)),
   addi 162 0x1c7d (-1) (r 24), jump 164 0xb7c5 (-16), addi 166 0x0b85 1 (r 23),
   scalar 168 0x1f74b823 (.STORE (496,r 23,r 9,8)),
   scalar 172 0x06000293 (.ITYPE (96,r 0,r 5,.ADDI)),
   scalar 176 0x025b02b3 (.MUL (r 5,r 22,r 5,lowProduct)),
   scalar 180 0x1f848c13 (.ITYPE (504,r 9,r 24,.ADDI)), cadd 184 0x9c16 (r 24) (r 5),
   scalar 186 0x013c0023 (.STORE (0,r 19,r 24,1)), scalar 190 0x015c00a3 (.STORE (1,r 21,r 24,1)),
   scalar 194 0x008c0513 (.ITYPE (8,r 24,r 10,.ADDI)), move 198 0x85ca (r 11) (r 18),
   move 200 0x864e (r 12) (r 19), scalar 202 0xdc7fe0ef (.JAL (-4666,r 1)),
   scalar 206 0x018c0513 (.ITYPE (24,r 24,r 10,.ADDI)), move 210 0x85d2 (r 11) (r 20),
   move 212 0x8656 (r 12) (r 21), scalar 214 0xdbbfe0ef (.JAL (-4678,r 1)),
   li 218 0x4501 0 (r 10), jump 220 0xa011 2, li 222 0x4505 1 (r 10),
   loadSite 224 0x6082 0 (r 1), loadSite 226 0x6422 1 (r 8), loadSite 228 0x64c2 2 (r 9),
   loadSite 230 0x6962 3 (r 18), loadSite 232 0x7982 4 (r 19), loadSite 234 0x7a22 5 (r 20),
   loadSite 236 0x7ac2 6 (r 21), loadSite 238 0x7b62 7 (r 22), loadSite 240 0x6b86 8 (r 23),
   loadSite 242 0x6c26 9 (r 24), loadSite 244 0x6cc6 10 (r 25), loadSite 246 0x6d66 11 (r 26),
   loadSite 248 0x7d86 12 (r 27),
   ⟨250,.compressed 0x6165,.C_ADDI16SP 7,.ITYPE (112,r 2,r 2,.ADDI)⟩,
   ⟨252,.compressed 0x8082,.C_JR (r 1),.JALR (0,r 1,r 0)⟩]

abbrev SiteIndex := Fin 92
def siteAt (i : SiteIndex) : Site := sites[i.val]'(by exact i.isLt)
def sitePC (base : Address) (i : SiteIndex) : Address := base + BitVec.ofNat 64 (siteAt i).offset

def image : List UInt8 := (sites.flatMap (·.encoding.bytes)).map UInt8.ofBitVec

def expand : instruction → Option ExecutionResult
  | .C_BEQZ (imm,src) => some (execute_C_BEQZ imm src)
  | .C_ADDI (imm,dst) => some (execute_C_ADDI imm dst)
  | .C_J imm => some (execute_C_J imm)
  | i => Discv5.CandidateFind.RISCV64.expand i

def execute (i : instruction) : SailM ExecutionResult :=
  match expand i with
  | some (.ExecuteAs ins) => executeScalar ins
  | _ => executeScalar i

def retireDecoded (width : Nat) (i : instruction) : SailM Bool := do
  let pc ← get_arch_pc ()
  set_next_pc (pc + BitVec.ofNat 64 width)
  match ← execute i with
  | .Retire_Success () => tick_pc (); pure true
  | _ => pure false

def callerCode (base : Address) : Region := ⟨base,256⟩
def copyPC (base : Address) : Address := base - 4464#64

end Discv5.EntrySet.RISCV64
