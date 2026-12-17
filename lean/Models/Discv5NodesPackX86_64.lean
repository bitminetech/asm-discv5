import X86.Semantics
import Models.Discv5NodesPackImage
import Proofs.Baseline

namespace Discv5.NodesPack.X86_64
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
   encoding [0x48, 0x83, 0xec, 0x18] (.bin .sub .q (.reg .rsp) (.imm 24)),
   encoding [0x49, 0x89, 0xff] (.mov .q (.reg .r15) (.reg .rdi)),
   encoding [0x48, 0x89, 0xf3] (.mov .q (.reg .rbx) (.reg .rsi)),
   encoding [0x48, 0x89, 0xd5] (.mov .q (.reg .rbp) (.reg .rdx)),
   encoding [0x49, 0x89, 0xcc] (.mov .q (.reg .r12) (.reg .rcx)),
   encoding [0x45, 0x31, 0xed] (.bin .xor .d (.reg .r13) (.reg .r13)),
   encoding [0x45, 0x31, 0xf6] (.bin .xor .d (.reg .r14) (.reg .r14)),
   encoding [0x4c, 0x89, 0x2c, 0x24] (.mov .q (.mem {base := some .rsp, disp := 0}) (.reg .r13)),
   encoding [0x48, 0xc7, 0x44, 0x24, 0x08, 0x00, 0x00, 0x00, 0x00] (.mov .q (.mem {base := some .rsp, disp := 8}) (.imm 0)),
   encoding [0x49, 0x39, 0xdd] (.bin .cmp .q (.reg .r13) (.reg .rbx)),
   encoding [0x73, 0x28] (.jcc .ae (40)),
   encoding [0x4b, 0x8b, 0xb4, 0xef, 0x60, 0x34, 0x00, 0x00] (.mov .q (.reg .rsi) (.mem {base := some .r15, index := some .r13, scale := .s8, disp := 13408})),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0xe8, 0xfe, 0xfe, 0xff, 0xff] (.call (.rel (-258))),
   encoding [0x48, 0x03, 0x54, 0x24, 0x08] (.bin .add .q (.reg .rdx) (.mem {base := some .rsp, disp := 8})),
   encoding [0x48, 0x81, 0xfa, 0xe8, 0x03, 0x00, 0x00] (.bin .cmp .q (.reg .rdx) (.imm 1000)),
   encoding [0x77, 0x0a] (.jcc .a (10)),
   encoding [0x48, 0x89, 0x54, 0x24, 0x08] (.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rdx)),
   encoding [0x49, 0xff, 0xc5] (.un .inc .q (.reg .r13)),
   encoding [0xeb, 0xd3] (.jmp (.rel (-45))),
   encoding [0x49, 0xff, 0xc6] (.un .inc .q (.reg .r14)),
   encoding [0x48, 0x85, 0xed] (.bin .test .q (.reg .rbp) (.reg .rbp)),
   encoding [0x74, 0x17] (.jcc .e (23)),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x48, 0x8b, 0x34, 0x24] (.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 0})),
   encoding [0x4c, 0x89, 0xea] (.mov .q (.reg .rdx) (.reg .r13)),
   encoding [0x4c, 0x89, 0xe1] (.mov .q (.reg .rcx) (.reg .r12)),
   encoding [0x4c, 0x8b, 0x44, 0x24, 0x08] (.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 8})),
   encoding [0xe8, 0xf7, 0xfe, 0xff, 0xff] (.call (.rel (-265))),
   encoding [0x49, 0x39, 0xdd] (.bin .cmp .q (.reg .r13) (.reg .rbx)),
   encoding [0x72, 0xa2] (.jcc .b (-94)),
   encoding [0x4c, 0x89, 0xf0] (.mov .q (.reg .rax) (.reg .r14)),
   encoding [0x48, 0x83, 0xc4, 0x18] (.bin .add .q (.reg .rsp) (.imm 24)),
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
  [0, 1, 2, 4, 6, 8, 10, 14, 17, 20, 23, 26, 29, 32, 36, 45, 48, 50, 58, 61, 66, 71, 78, 80, 85, 88, 90, 93, 96, 98, 101, 105, 108, 111, 116, 121, 124, 126, 129, 133, 135, 137, 139, 141, 142, 143]
abbrev Site := Fin 46
def sitePC (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 offsets[i.val]!
def instructionAt (i : Site) : Instr := instructions[i.val]!
def memoryImage (base : Address) (m : Mem) : List UInt8 :=
  (List.range Image.x86_64.length).map (fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i)))
def ImageLoaded (base : Address) (m : Mem) : Prop := memoryImage base m = Image.x86_64
def fetch (base : Address) (s : Cpu) : Option Instr :=
  let off := (s.rip - base).toNat
  if off ∈ offsets then decode ((memoryImage base s.mem).drop off) else none

end Discv5.NodesPack.X86_64
