import X86.Semantics
import Models.Discv5OnPongImage
import Proofs.Baseline

namespace Discv5.OnPong.X86_64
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
   encoding [0x49, 0x83, 0x7f, 0x48, 0x08] (.bin .cmp .q (.mem {base := some .r15, disp := 72}) (.imm 8)),
   encoding [0x0f, 0x85, 0x5e, 0x01, 0x00, 0x00] (.jcc .ne (350)),
   encoding [0xbe, 0x01, 0x00, 0x00, 0x00] (.mov .d (.reg .rsi) (.imm 1)),
   encoding [0xe8, 0xca, 0xfc, 0xff, 0xff] (.call (.rel (-822))),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x48, 0x89, 0xc6] (.mov .q (.reg .rsi) (.reg .rax)),
   encoding [0xe8, 0xff, 0xfc, 0xff, 0xff] (.call (.rel (-769))),
   encoding [0x48, 0x85, 0xd2] (.bin .test .q (.reg .rdx) (.reg .rdx)),
   encoding [0x0f, 0x84, 0x40, 0x01, 0x00, 0x00] (.jcc .e (320)),
   encoding [0x48, 0x89, 0xc5] (.mov .q (.reg .rbp) (.reg .rax)),
   encoding [0x49, 0x8d, 0x7f, 0x40] (.lea .q .rdi {base := some .r15, disp := 64}),
   encoding [0xbe, 0x08, 0x00, 0x00, 0x00] (.mov .d (.reg .rsi) (.imm 8)),
   encoding [0xe8, 0xf5, 0xcd, 0xff, 0xff] (.call (.rel (-12811))),
   encoding [0x48, 0x89, 0xc2] (.mov .q (.reg .rdx) (.reg .rax)),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x49, 0x8d, 0xb7, 0xb0, 0x00, 0x00, 0x00] (.lea .q .rsi {base := some .r15, disp := 176}),
   encoding [0xb9, 0x01, 0x00, 0x00, 0x00] (.mov .d (.reg .rcx) (.imm 1)),
   encoding [0xe8, 0xae, 0xea, 0xff, 0xff] (.call (.rel (-5458))),
   encoding [0x48, 0x85, 0xc0] (.bin .test .q (.reg .rax) (.reg .rax)),
   encoding [0x0f, 0x84, 0x0f, 0x01, 0x00, 0x00] (.jcc .e (271)),
   encoding [0x48, 0x89, 0xc3] (.mov .q (.reg .rbx) (.reg .rax)),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0xbe, 0x02, 0x00, 0x00, 0x00] (.mov .d (.reg .rsi) (.imm 2)),
   encoding [0xe8, 0x75, 0xfc, 0xff, 0xff] (.call (.rel (-907))),
   encoding [0x48, 0x85, 0xc0] (.bin .test .q (.reg .rax) (.reg .rax)),
   encoding [0x0f, 0x84, 0xb4, 0x00, 0x00, 0x00] (.jcc .e (180)),
   encoding [0x49, 0x89, 0xc5] (.mov .q (.reg .r13) (.reg .rax)),
   encoding [0x49, 0x83, 0x7d, 0x00, 0x01] (.bin .cmp .q (.mem {base := some .r13, disp := 0}) (.imm 1)),
   encoding [0x0f, 0x85, 0xa6, 0x00, 0x00, 0x00] (.jcc .ne (166)),
   encoding [0x4d, 0x8b, 0x75, 0x10] (.mov .q (.reg .r14) (.mem {base := some .r13, disp := 16})),
   encoding [0x49, 0x83, 0xfe, 0x04] (.bin .cmp .q (.reg .r14) (.imm 4)),
   encoding [0x74, 0x0a] (.jcc .e (10)),
   encoding [0x49, 0x83, 0xfe, 0x10] (.bin .cmp .q (.reg .r14) (.imm 16)),
   encoding [0x0f, 0x85, 0x92, 0x00, 0x00, 0x00] (.jcc .ne (146)),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0xbe, 0x03, 0x00, 0x00, 0x00] (.mov .d (.reg .rsi) (.imm 3)),
   encoding [0xe8, 0x3d, 0xfc, 0xff, 0xff] (.call (.rel (-963))),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x48, 0x89, 0xc6] (.mov .q (.reg .rsi) (.reg .rax)),
   encoding [0xe8, 0x72, 0xfc, 0xff, 0xff] (.call (.rel (-910))),
   encoding [0x48, 0x85, 0xd2] (.bin .test .q (.reg .rdx) (.reg .rdx)),
   encoding [0x74, 0x75] (.jcc .e (117)),
   encoding [0x48, 0x3d, 0x00, 0x00, 0x01, 0x00] (.bin .cmp .q (.reg .rax) (.imm 65536)),
   encoding [0x73, 0x6d] (.jcc .ae (109)),
   encoding [0x48, 0x89, 0x04, 0x24] (.mov .q (.mem {base := some .rsp, disp := 0}) (.reg .rax)),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0xbe, 0x04, 0x00, 0x00, 0x00] (.mov .d (.reg .rsi) (.imm 4)),
   encoding [0xba, 0x50, 0x00, 0x00, 0x00] (.mov .d (.reg .rdx) (.imm 80)),
   encoding [0xe8, 0x1f, 0xe6, 0xff, 0xff] (.call (.rel (-6625))),
   encoding [0x48, 0x85, 0xc0] (.bin .test .q (.reg .rax) (.reg .rax)),
   encoding [0x74, 0x52] (.jcc .e (82)),
   encoding [0x49, 0x89, 0xc4] (.mov .q (.reg .r12) (.reg .rax)),
   encoding [0x48, 0x8b, 0x04, 0x24] (.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 0})),
   encoding [0x49, 0x89, 0x44, 0x24, 0x10] (.mov .q (.mem {base := some .r12, disp := 16}) (.reg .rax)),
   encoding [0xb8, 0x04, 0x00, 0x00, 0x00] (.mov .d (.reg .rax) (.imm 4)),
   encoding [0xb9, 0x06, 0x00, 0x00, 0x00] (.mov .d (.reg .rcx) (.imm 6)),
   encoding [0x49, 0x83, 0xfe, 0x04] (.bin .cmp .q (.reg .r14) (.imm 4)),
   encoding [0x48, 0x0f, 0x45, 0xc1] (.cmov .ne .q .rax (.reg .rcx)),
   encoding [0x49, 0x89, 0x44, 0x24, 0x18] (.mov .q (.mem {base := some .r12, disp := 24}) (.reg .rax)),
   encoding [0x49, 0x8d, 0x7c, 0x24, 0x20] (.lea .q .rdi {base := some .r12, disp := 32}),
   encoding [0x49, 0x8b, 0x75, 0x08] (.mov .q (.reg .rsi) (.mem {base := some .r13, disp := 8})),
   encoding [0x49, 0x8d, 0xb4, 0x37, 0xc0, 0x24, 0x00, 0x00] (.lea .q .rsi {base := some .r15, index := some .rsi, scale := .s1, disp := 9408}),
   encoding [0x4c, 0x89, 0xf2] (.mov .q (.reg .rdx) (.reg .r14)),
   encoding [0xe8, 0x8e, 0xcc, 0xff, 0xff] (.call (.rel (-13170))),
   encoding [0x49, 0x8d, 0x7c, 0x24, 0x30] (.lea .q .rdi {base := some .r12, disp := 48}),
   encoding [0x49, 0x8d, 0xb7, 0xb0, 0x00, 0x00, 0x00] (.lea .q .rsi {base := some .r15, disp := 176}),
   encoding [0xba, 0x20, 0x00, 0x00, 0x00] (.mov .d (.reg .rdx) (.imm 32)),
   encoding [0xe8, 0x78, 0xcc, 0xff, 0xff] (.call (.rel (-13192))),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x48, 0x89, 0xde] (.mov .q (.reg .rsi) (.reg .rbx)),
   encoding [0xba, 0x01, 0x00, 0x00, 0x00] (.mov .d (.reg .rdx) (.imm 1)),
   encoding [0xe8, 0xd8, 0xf6, 0xff, 0xff] (.call (.rel (-2344))),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x48, 0x89, 0xde] (.mov .q (.reg .rsi) (.reg .rbx)),
   encoding [0xe8, 0x8d, 0xea, 0xff, 0xff] (.call (.rel (-5491))),
   encoding [0x48, 0x85, 0xc0] (.bin .test .q (.reg .rax) (.reg .rax)),
   encoding [0x74, 0x22] (.jcc .e (34)),
   encoding [0x49, 0x89, 0xc4] (.mov .q (.reg .r12) (.reg .rax)),
   encoding [0x49, 0x3b, 0x6c, 0x24, 0x70] (.bin .cmp .q (.reg .rbp) (.mem {base := some .r12, disp := 112})),
   encoding [0x76, 0x18] (.jcc .be (24)),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x4c, 0x89, 0xe6] (.mov .q (.reg .rsi) (.reg .r12)),
   encoding [0xba, 0x03, 0x03, 0x00, 0x00] (.mov .d (.reg .rdx) (.imm 771)),
   encoding [0xb9, 0x01, 0x00, 0x00, 0x00] (.mov .d (.reg .rcx) (.imm 1)),
   encoding [0x45, 0x31, 0xc0] (.bin .xor .d (.reg .r8) (.reg .r8)),
   encoding [0xe8, 0x96, 0xf5, 0xff, 0xff] (.call (.rel (-2666))),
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
  [0, 1, 2, 4, 6, 8, 10, 14, 17, 22, 28, 33, 38, 41, 44, 49, 52, 58, 61, 65, 70, 75, 78, 81, 88, 93, 98, 101, 107, 110, 113, 118, 123, 126, 132, 135, 140, 146, 150, 154, 156, 160, 166, 169, 174, 179, 182, 185, 190, 193, 195, 201, 203, 207, 210, 215, 220, 225, 228, 230, 233, 237, 242, 247, 252, 256, 260, 265, 270, 274, 282, 285, 290, 295, 302, 307, 312, 315, 318, 323, 328, 331, 334, 339, 342, 344, 347, 352, 354, 357, 360, 365, 370, 373, 378, 382, 384, 386, 388, 390, 391, 392]
abbrev Site := Fin 102
def sitePC (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 offsets[i.val]!
def instructionAt (i : Site) : Instr := instructions[i.val]!
def memoryImage (base : Address) (m : Mem) : List UInt8 :=
  (List.range Image.x86_64.length).map (fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i)))
def ImageLoaded (base : Address) (m : Mem) : Prop := memoryImage base m = Image.x86_64
def fetch (base : Address) (s : Cpu) : Option Instr :=
  let off := (s.rip - base).toNat
  if off ∈ offsets then decode ((memoryImage base s.mem).drop off) else none

end Discv5.OnPong.X86_64
