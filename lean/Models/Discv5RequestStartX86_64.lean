import X86.Semantics
import Models.Discv5RequestStartImage
import Proofs.Baseline

namespace Discv5.RequestStart.X86_64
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
   encoding [0x4d, 0x8b, 0x77, 0x08] (.mov .q (.reg .r14) (.mem {base := some .r15, disp := 8})),
   encoding [0x49, 0x81, 0xc6, 0xb0, 0x8e, 0x03, 0x00] (.bin .add .q (.reg .r14) (.imm 233136)),
   encoding [0xb9, 0x20, 0x00, 0x00, 0x00] (.mov .d (.reg .rcx) (.imm 32)),
   encoding [0x41, 0x80, 0x7e, 0x7c, 0x00] (.bin .cmp .b (.mem {base := some .r14, disp := 124}) (.imm 0)),
   encoding [0x74, 0x13] (.jcc .e (19)),
   encoding [0x49, 0x81, 0xc6, 0x98, 0x00, 0x00, 0x00] (.bin .add .q (.reg .r14) (.imm 152)),
   encoding [0x48, 0xff, 0xc9] (.un .dec .q (.reg .rcx)),
   encoding [0x75, 0xed] (.jcc .ne (-19)),
   encoding [0x31, 0xc0] (.bin .xor .d (.reg .rax) (.reg .rax)),
   encoding [0xe9, 0xae, 0x00, 0x00, 0x00] (.jmp (.rel (174))),
   encoding [0x4c, 0x89, 0xf7] (.mov .q (.reg .rdi) (.reg .r14)),
   encoding [0xbe, 0x98, 0x00, 0x00, 0x00] (.mov .d (.reg .rsi) (.imm 152)),
   encoding [0xe8, 0x5c, 0xd6, 0xff, 0xff] (.call (.rel (-10660))),
   encoding [0x4c, 0x89, 0xf7] (.mov .q (.reg .rdi) (.reg .r14)),
   encoding [0x48, 0x89, 0xde] (.mov .q (.reg .rsi) (.reg .rbx)),
   encoding [0xba, 0x68, 0x00, 0x00, 0x00] (.mov .d (.reg .rdx) (.imm 104)),
   encoding [0xe8, 0x3c, 0xd6, 0xff, 0xff] (.call (.rel (-10692))),
   encoding [0x49, 0x8b, 0x4f, 0x08] (.mov .q (.reg .rcx) (.mem {base := some .r15, disp := 8})),
   encoding [0x48, 0x8b, 0x81, 0xb0, 0x00, 0x00, 0x00] (.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 176})),
   encoding [0x48, 0xff, 0xc0] (.un .inc .q (.reg .rax)),
   encoding [0x48, 0x89, 0x81, 0xb0, 0x00, 0x00, 0x00] (.mov .q (.mem {base := some .rcx, disp := 176}) (.reg .rax)),
   encoding [0x49, 0x89, 0x46, 0x68] (.mov .q (.mem {base := some .r14, disp := 104}) (.reg .rax)),
   encoding [0x41, 0xc6, 0x46, 0x7c, 0x01] (.mov .b (.mem {base := some .r14, disp := 124}) (.imm 1)),
   encoding [0x41, 0x88, 0x6e, 0x7d] (.mov .b (.mem {base := some .r14, disp := 125}) (.reg .rbp)),
   encoding [0x48, 0x89, 0xe8] (.mov .q (.reg .rax) (.reg .rbp)),
   encoding [0x48, 0xc1, 0xe8, 0x08] (.shift .shr .q (.reg .rax) (.imm8 8)),
   encoding [0x41, 0x88, 0x46, 0x7e] (.mov .b (.mem {base := some .r14, disp := 126}) (.reg .rax)),
   encoding [0x48, 0xc1, 0xe8, 0x08] (.shift .shr .q (.reg .rax) (.imm8 8)),
   encoding [0x41, 0x88, 0x46, 0x7f] (.mov .b (.mem {base := some .r14, disp := 127}) (.reg .rax)),
   encoding [0x49, 0x8b, 0x47, 0x18] (.mov .q (.reg .rax) (.mem {base := some .r15, disp := 24})),
   encoding [0x48, 0x05, 0xe8, 0x03, 0x00, 0x00] (.bin .add .q (.reg .rax) (.imm 1000)),
   encoding [0x49, 0x89, 0x86, 0x80, 0x00, 0x00, 0x00] (.mov .q (.mem {base := some .r14, disp := 128}) (.reg .rax)),
   encoding [0x45, 0x88, 0xa6, 0x88, 0x00, 0x00, 0x00] (.mov .b (.mem {base := some .r14, disp := 136}) (.reg .r12)),
   encoding [0x45, 0x89, 0xae, 0x8c, 0x00, 0x00, 0x00] (.mov .d (.mem {base := some .r14, disp := 140}) (.reg .r13)),
   encoding [0x4c, 0x89, 0xe8] (.mov .q (.reg .rax) (.reg .r13)),
   encoding [0x48, 0xc1, 0xe8, 0x20] (.shift .shr .q (.reg .rax) (.imm8 32)),
   encoding [0x66, 0x41, 0x89, 0x86, 0x90, 0x00, 0x00, 0x00] (.mov .w (.mem {base := some .r14, disp := 144}) (.reg .rax)),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x4c, 0x89, 0xf6] (.mov .q (.reg .rsi) (.reg .r14)),
   encoding [0xe8, 0x6e, 0xfe, 0xff, 0xff] (.call (.rel (-402))),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x4c, 0x89, 0xf6] (.mov .q (.reg .rsi) (.reg .r14)),
   encoding [0x49, 0x8d, 0x56, 0x48] (.lea .q .rdx {base := some .r14, disp := 72}),
   encoding [0xe8, 0xff, 0xf9, 0xff, 0xff] (.call (.rel (-1537))),
   encoding [0x49, 0x8d, 0x7e, 0x70] (.lea .q .rdi {base := some .r14, disp := 112}),
   encoding [0x48, 0x89, 0xc6] (.mov .q (.reg .rsi) (.reg .rax)),
   encoding [0xba, 0x0c, 0x00, 0x00, 0x00] (.mov .d (.reg .rdx) (.imm 12)),
   encoding [0xe8, 0xae, 0xd5, 0xff, 0xff] (.call (.rel (-10834))),
   encoding [0x4c, 0x89, 0xf0] (.mov .q (.reg .rax) (.reg .r14)),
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
  [0, 1, 2, 4, 6, 8, 10, 14, 17, 20, 23, 26, 29, 33, 40, 45, 50, 52, 59, 62, 64, 66, 71, 74, 79, 84, 87, 90, 95, 100, 104, 111, 114, 121, 125, 130, 134, 137, 141, 145, 149, 153, 157, 163, 170, 177, 184, 187, 191, 199, 202, 205, 210, 213, 216, 220, 225, 229, 232, 237, 242, 245, 249, 251, 253, 255, 257, 258, 259]
abbrev Site := Fin 69
def sitePC (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 offsets[i.val]!
def instructionAt (i : Site) : Instr := instructions[i.val]!
def memoryImage (base : Address) (m : Mem) : List UInt8 :=
  (List.range Image.x86_64.length).map (fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i)))
def ImageLoaded (base : Address) (m : Mem) : Prop := memoryImage base m = Image.x86_64
def fetch (base : Address) (s : Cpu) : Option Instr :=
  let off := (s.rip - base).toNat
  if off ∈ offsets then decode ((memoryImage base s.mem).drop off) else none

end Discv5.RequestStart.X86_64
