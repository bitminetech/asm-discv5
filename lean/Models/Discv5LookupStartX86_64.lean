import X86.Semantics
import Models.Discv5LookupStartImage
import Proofs.Baseline

namespace Discv5.LookupStart.X86_64
open X86 Discv5.Baseline
private def encoding (bytes : List UInt8) (op : Op) : List UInt8 × Instr := (bytes, ⟨op,bytes.length⟩)

def encodings : List (List UInt8 × Instr) :=
  [
   encoding [0x53] (.push .q (.reg .rbx)),
   encoding [0x55] (.push .q (.reg .rbp)),
   encoding [0x41, 0x54] (.push .q (.reg .r12)),
   encoding [0x41, 0x55] (.push .q (.reg .r13)),
   encoding [0x41, 0x56] (.push .q (.reg .r14)),
   encoding [0x41, 0x57] (.push .q (.reg .r15)),
   encoding [0x48, 0x83, 0xec, 0x08] (.bin .sub .q (.reg .rsp) (.imm 8)),
   encoding [0x49, 0x89, 0xff] (.mov .q (.reg .r15) (.reg .rdi)),
   encoding [0x48, 0x89, 0xf3] (.mov .q (.reg .rbx) (.reg .rsi)),
   encoding [0x49, 0x8b, 0x6f, 0x08] (.mov .q (.reg .rbp) (.mem {base := some .r15, disp := 8})),
   encoding [0x48, 0x81, 0xc5, 0xb0, 0xa1, 0x03, 0x00] (.bin .add .q (.reg .rbp) (.imm 238000)),
   encoding [0x41, 0xbc, 0x04, 0x00, 0x00, 0x00] (.mov .d (.reg .r12) (.imm 4)),
   encoding [0x48, 0x83, 0x7d, 0x20, 0x00] (.bin .cmp .q (.mem {base := some .rbp, disp := 32}) (.imm 0)),
   encoding [0x74, 0x1b] (.jcc .e (27)),
   encoding [0x48, 0x81, 0xc5, 0x38, 0x07, 0x00, 0x00] (.bin .add .q (.reg .rbp) (.imm 1848)),
   encoding [0x49, 0xff, 0xcc] (.un .dec .q (.reg .r12)),
   encoding [0x75, 0xed] (.jcc .ne (-19)),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x48, 0x89, 0xde] (.mov .q (.reg .rsi) (.reg .rbx)),
   encoding [0x31, 0xd2] (.bin .xor .d (.reg .rdx) (.reg .rdx)),
   encoding [0xe8, 0x8b, 0xf9, 0xff, 0xff] (.call (.rel (-1653))),
   encoding [0xeb, 0x62] (.jmp (.rel (98))),
   encoding [0x48, 0x89, 0xef] (.mov .q (.reg .rdi) (.reg .rbp)),
   encoding [0xbe, 0x38, 0x07, 0x00, 0x00] (.mov .d (.reg .rsi) (.imm 1848)),
   encoding [0xe8, 0x3c, 0xd1, 0xff, 0xff] (.call (.rel (-11972))),
   encoding [0x48, 0x89, 0xef] (.mov .q (.reg .rdi) (.reg .rbp)),
   encoding [0x48, 0x89, 0xde] (.mov .q (.reg .rsi) (.reg .rbx)),
   encoding [0xba, 0x20, 0x00, 0x00, 0x00] (.mov .d (.reg .rdx) (.imm 32)),
   encoding [0xe8, 0x1c, 0xd1, 0xff, 0xff] (.call (.rel (-12004))),
   encoding [0x48, 0xc7, 0x45, 0x20, 0x01, 0x00, 0x00, 0x00] (.mov .q (.mem {base := some .rbp, disp := 32}) (.imm 1)),
   encoding [0x4d, 0x8b, 0x6f, 0x08] (.mov .q (.reg .r13) (.mem {base := some .r15, disp := 8})),
   encoding [0x49, 0x81, 0xc5, 0x30, 0x08, 0x00, 0x00] (.bin .add .q (.reg .r13) (.imm 2096)),
   encoding [0x41, 0xbe, 0xba, 0x01, 0x00, 0x00] (.mov .d (.reg .r14) (.imm 442)),
   encoding [0x41, 0x80, 0x7d, 0x68, 0x01] (.bin .cmp .b (.mem {base := some .r13, disp := 104}) (.imm 1)),
   encoding [0x75, 0x0e] (.jcc .ne (14)),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x48, 0x89, 0xee] (.mov .q (.reg .rsi) (.reg .rbp)),
   encoding [0x4c, 0x89, 0xea] (.mov .q (.reg .rdx) (.reg .r13)),
   encoding [0xe8, 0xee, 0xfc, 0xff, 0xff] (.call (.rel (-786))),
   encoding [0x49, 0x81, 0xc5, 0xc0, 0x01, 0x00, 0x00] (.bin .add .q (.reg .r13) (.imm 448)),
   encoding [0x49, 0xff, 0xce] (.un .dec .q (.reg .r14)),
   encoding [0x75, 0xdf] (.jcc .ne (-33)),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x48, 0x89, 0xee] (.mov .q (.reg .rsi) (.reg .rbp)),
   encoding [0xe8, 0x57, 0xfe, 0xff, 0xff] (.call (.rel (-425))),
   encoding [0x48, 0x83, 0xc4, 0x08] (.bin .add .q (.reg .rsp) (.imm 8)),
   encoding [0x41, 0x5f] (.pop .q (.reg .r15)),
   encoding [0x41, 0x5e] (.pop .q (.reg .r14)),
   encoding [0x41, 0x5d] (.pop .q (.reg .r13)),
   encoding [0x41, 0x5c] (.pop .q (.reg .r12)),
   encoding [0x5d] (.pop .q (.reg .rbp)),
   encoding [0x5b] (.pop .q (.reg .rbx)),
   encoding [0xc3] (.ret)
  ]

def instructions : List Instr := encodings.map Prod.snd
def decode (bytes : List UInt8) : Option Instr :=
  (encodings.find? fun form => bytes.take form.1.length == form.1).map Prod.snd

def offsets : List Nat :=
  [0, 1, 2, 4, 6, 8, 10, 14, 17, 20, 24, 31, 37, 42, 44, 51, 54, 56, 59, 62, 64, 69, 71, 74, 79, 84, 87, 90, 95, 100, 108, 112, 119, 125, 130, 132, 135, 138, 141, 146, 153, 156, 158, 161, 164, 169, 173, 175, 177, 179, 181, 182, 183]
abbrev Site := Fin 53
def sitePC (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 offsets[i.val]!
def instructionAt (i : Site) : Instr := instructions[i.val]!
def memoryImage (base : Address) (m : Mem) : List UInt8 :=
  (List.range Image.x86_64.length).map (fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i)))
def ImageLoaded (base : Address) (m : Mem) : Prop := memoryImage base m = Image.x86_64
def fetch (base : Address) (s : Cpu) : Option Instr :=
  let off := (s.rip - base).toNat
  if off ∈ offsets then decode ((memoryImage base s.mem).drop off) else none

end Discv5.LookupStart.X86_64
