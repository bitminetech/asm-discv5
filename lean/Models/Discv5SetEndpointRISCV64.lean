import Models.Discv5SetEndpointRISCV64Image
import Models.Discv5EntrySetRISCV64
import Models.Discv5StoreBERISCV64
import Reference.Discv5SetEndpoint

noncomputable section
namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine Site Encoding)
open Discv5.Bucket.RISCV64 (loadSite storeSite)
open Discv5.Action.RISCV64 (move scalar)
open Discv5.EntrySet.RISCV64 (li jump)
private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0,.compressed 0x7119,.C_ADDI16SP (-8),.ITYPE (-128,r 2,r 2,.ADDI)⟩,
   storeSite 2 0xe006 0 (r 1),
   storeSite 4 0xe422 1 (r 8),
   storeSite 6 0xe826 2 (r 9),
   storeSite 8 0xec4a 3 (r 18),
   storeSite 10 0xf04e 4 (r 19),
   storeSite 12 0xf452 5 (r 20),
   storeSite 14 0xf856 6 (r 21),
   storeSite 16 0xfc5a 7 (r 22),
   storeSite 18 0xe0de 8 (r 23),
   storeSite 20 0xe4e2 9 (r 24),
   storeSite 22 0xe8e6 10 (r 25),
   storeSite 24 0xecea 11 (r 26),
   storeSite 26 0xf0ee 12 (r 27),
   move 28 0x84aa (r 9) (r 10),
   move 30 0x892e (r 18) (r 11),
   li 32 0x4b01 0 (r 22),
   scalar 34 0x00893283 (.LOAD (8,(r 18),(r 5),false,8)),
   li 38 0x4891 4 (r 17),
   scalar 40 0x03129563 (.BTYPE (42,(r 17),(r 5),.BNE)),
   move 44 0x8526 (r 10) (r 9),
   scalar 46 0xfffff597 (.UTYPE (-1,(r 11),.AUIPC)),
   scalar 50 0x3d658593 (.ITYPE (982,(r 11),(r 11),.ADDI)),
   li 54 0x4609 2 (r 12),
   scalar 56 0x01090693 (.ITYPE (16,(r 18),(r 13),.ADDI)),
   li 60 0x4711 4 (r 14),
   scalar 62 0xda3ff0ef (.JAL (-606,r 1)),
   scalar 66 0x00ab6b33 (.RTYPE ((r 10),(r 22),(r 22),.OR)),
   scalar 70 0xfffff997 (.UTYPE (-1,(r 19),.AUIPC)),
   scalar 74 0x3c298993 (.ITYPE (962,(r 19),(r 19),.ADDI)),
   li 78 0x4a0d 3 (r 20),
   jump 80 0xa035 22,
   li 82 0x4899 6 (r 17),
   scalar 84 0x05129c63 (.BTYPE (88,(r 17),(r 5),.BNE)),
   move 88 0x8526 (r 10) (r 9),
   scalar 90 0xfffff597 (.UTYPE (-1,(r 11),.AUIPC)),
   scalar 94 0x3b258593 (.ITYPE (946,(r 11),(r 11),.ADDI)),
   li 98 0x460d 3 (r 12),
   scalar 100 0x01090693 (.ITYPE (16,(r 18),(r 13),.ADDI)),
   li 104 0x4741 16 (r 14),
   scalar 106 0xd77ff0ef (.JAL (-650,r 1)),
   scalar 110 0x00ab6b33 (.RTYPE ((r 10),(r 22),(r 22),.OR)),
   scalar 114 0xfffff997 (.UTYPE (-1,(r 19),.AUIPC)),
   scalar 118 0x39e98993 (.ITYPE (926,(r 19),(r 19),.ADDI)),
   li 122 0x4a11 4 (r 20),
   scalar 124 0x00093283 (.LOAD (0,(r 18),(r 5),false,8)),
   scalar 128 0x02028663 (.BTYPE (44,r 0,(r 5),.BEQ)),
   li 132 0x4a89 2 (r 21),
   scalar 134 0x10000893 (.ITYPE (256,r 0,(r 17),.ADDI)),
   scalar 138 0x0112f363 (.BTYPE (6,(r 17),(r 5),.BGEU)),
   li 142 0x4a85 1 (r 21),
   ⟨144,.compressed 0x1888,.C_ADDI4SPN (.Cregidx 2,28),.ITYPE (112,r 2,r 10,.ADDI)⟩,
   move 146 0x8596 (r 11) (r 5),
   move 148 0x8656 (r 12) (r 21),
   scalar 150 0xc9bfe0ef (.JAL (-4966,r 1)),
   move 154 0x8526 (r 10) (r 9),
   move 156 0x85ce (r 11) (r 19),
   move 158 0x8652 (r 12) (r 20),
   ⟨160,.compressed 0x1894,.C_ADDI4SPN (.Cregidx 5,28),.ITYPE (112,r 2,r 13,.ADDI)⟩,
   move 162 0x8756 (r 14) (r 21),
   scalar 164 0xd3dff0ef (.JAL (-708,r 1)),
   scalar 168 0x00ab6b33 (.RTYPE ((r 10),(r 22),(r 22),.OR)),
   move 172 0x855a (r 10) (r 22),
   loadSite 174 0x6082 0 (r 1),
   loadSite 176 0x6422 1 (r 8),
   loadSite 178 0x64c2 2 (r 9),
   loadSite 180 0x6962 3 (r 18),
   loadSite 182 0x7982 4 (r 19),
   loadSite 184 0x7a22 5 (r 20),
   loadSite 186 0x7ac2 6 (r 21),
   loadSite 188 0x7b62 7 (r 22),
   loadSite 190 0x6b86 8 (r 23),
   loadSite 192 0x6c26 9 (r 24),
   loadSite 194 0x6cc6 10 (r 25),
   loadSite 196 0x6d66 11 (r 26),
   loadSite 198 0x7d86 12 (r 27),
   ⟨200,.compressed 0x6109,.C_ADDI16SP (8),.ITYPE (128,r 2,r 2,.ADDI)⟩,
   ⟨202,.compressed 0x8082,.C_JR (r 1),.JALR (0,r 1,r 0)⟩]

def image : List UInt8 := (sites.flatMap (·.encoding.bytes)).map UInt8.ofBitVec

theorem image_eq : image = Discv5.SetEndpoint.Image.riscv64 := by decide +kernel

abbrev SiteIndex := Fin 78
def siteAt (i : SiteIndex) : Site := sites[i.val]'(by exact i.isLt)
def sitePC (base : Address) (i : SiteIndex) : Address :=
  base + BitVec.ofNat 64 (siteAt i).offset

def expand : instruction → Option ExecutionResult
  | .C_ADDI4SPN (dst, imm) => some (execute_C_ADDI4SPN dst imm)
  | i => Discv5.EntrySet.RISCV64.expand i

def executeScalar : instruction → SailM ExecutionResult
  | .UTYPE (imm, dst, op) => execute_UTYPE imm dst op
  | i => Discv5.CandidateFind.RISCV64.executeScalar i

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

def callerCode (base : Address) : Region := ⟨base, 204⟩
def entrySetPC (base : Address) : Address := base - 544#64
def storeBEPC (base : Address) : Address := base - 4816#64

end Discv5.SetEndpoint.RISCV64
