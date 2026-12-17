import X86.Semantics
import Models.Discv5NodesSendImage
import Proofs.Baseline

namespace Discv5.NodesSend.X86_64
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
   encoding [0x48, 0x89, 0xd5] (.mov .q (.reg .rbp) (.reg .rdx)),
   encoding [0x49, 0x89, 0xcc] (.mov .q (.reg .r12) (.reg .rcx)),
   encoding [0x4d, 0x89, 0xc5] (.mov .q (.reg .r13) (.reg .r8)),
   encoding [0xe8, 0x0e, 0xfd, 0xff, 0xff] (.call (.rel (-754))),
   encoding [0x48, 0x89, 0xc7] (.mov .q (.reg .rdi) (.reg .rax)),
   encoding [0x4c, 0x89, 0xe6] (.mov .q (.reg .rsi) (.reg .r12)),
   encoding [0xe8, 0x53, 0xcd, 0xff, 0xff] (.call (.rel (-12973))),
   encoding [0x48, 0x89, 0xc7] (.mov .q (.reg .rdi) (.reg .rax)),
   encoding [0x4c, 0x89, 0xee] (.mov .q (.reg .rsi) (.reg .r13)),
   encoding [0xba, 0xc0, 0x00, 0x00, 0x00] (.mov .d (.reg .rdx) (.imm 192)),
   encoding [0xe8, 0x83, 0xcc, 0xff, 0xff] (.call (.rel (-13181))),
   encoding [0x49, 0x89, 0xc6] (.mov .q (.reg .r14) (.reg .rax)),
   encoding [0x48, 0x39, 0xeb] (.bin .cmp .q (.reg .rbx) (.reg .rbp)),
   encoding [0x73, 0x23] (.jcc .ae 35),
   encoding [0x49, 0x8b, 0xb4, 0xdf, 0x60, 0x34, 0x00, 0x00] (.mov .q (.reg .rsi) (.mem {base := some .r15, index := some .rbx, scale := .s8, disp := 13408})),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0xe8, 0x7b, 0xff, 0xff, 0xff] (.call (.rel (-133))),
   encoding [0x4c, 0x89, 0xf7] (.mov .q (.reg .rdi) (.reg .r14)),
   encoding [0x48, 0x89, 0xc6] (.mov .q (.reg .rsi) (.reg .rax)),
   encoding [0xe8, 0x90, 0xcb, 0xff, 0xff] (.call (.rel (-13424))),
   encoding [0x49, 0x89, 0xc6] (.mov .q (.reg .r14) (.reg .rax)),
   encoding [0x48, 0xff, 0xc3] (.un .inc .q (.reg .rbx)),
   encoding [0xeb, 0xd8] (.jmp (.rel (-40))),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0xbe, 0x04, 0x00, 0x00, 0x00] (.mov .d (.reg .rsi) (.imm 4)),
   encoding [0x4c, 0x89, 0xf2] (.mov .q (.reg .rdx) (.reg .r14)),
   encoding [0xe8, 0x78, 0xfc, 0xff, 0xff] (.call (.rel (-904))),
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
  [0, 1, 2, 4, 6, 8, 10, 14, 17, 20, 23, 26, 29, 34, 37, 40, 45, 48, 51, 56, 61, 64, 67, 69, 77, 80, 85, 88, 91, 96, 99, 102, 104, 107, 112, 115, 120, 124, 126, 128, 130, 132, 133, 134]
abbrev Site := Fin 44
def sitePC (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 offsets[i.val]!
def instructionAt (i : Site) : Instr := instructions[i.val]!
def memoryImage (base : Address) (m : Mem) : List UInt8 :=
  (List.range Image.x86_64.length).map (fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i)))
def ImageLoaded (base : Address) (m : Mem) : Prop := memoryImage base m = Image.x86_64
def fetch (base : Address) (s : Cpu) : Option Instr :=
  let off := (s.rip - base).toNat
  if off ∈ offsets then decode ((memoryImage base s.mem).drop off) else none

end Discv5.NodesSend.X86_64
