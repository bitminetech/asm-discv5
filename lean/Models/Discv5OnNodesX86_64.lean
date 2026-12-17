import X86.Semantics
import Models.Discv5OnNodesImage
import Proofs.Baseline

namespace Discv5.OnNodes.X86_64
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
   encoding [0x0f, 0x85, 0x59, 0x01, 0x00, 0x00] (.jcc .ne (345)),
   encoding [0xbe, 0x01, 0x00, 0x00, 0x00] (.mov .d (.reg .rsi) (.imm 1)),
   encoding [0xe8, 0xca, 0xf6, 0xff, 0xff] (.call (.rel (-2358))),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x48, 0x89, 0xc6] (.mov .q (.reg .rsi) (.reg .rax)),
   encoding [0xe8, 0xff, 0xf6, 0xff, 0xff] (.call (.rel (-2305))),
   encoding [0x48, 0x85, 0xd2] (.bin .test .q (.reg .rdx) (.reg .rdx)),
   encoding [0x0f, 0x84, 0x3b, 0x01, 0x00, 0x00] (.jcc .e (315)),
   encoding [0x48, 0x89, 0x04, 0x24] (.mov .q (.mem {base := some .rsp, disp := 0}) (.reg .rax)),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0xbe, 0x02, 0x00, 0x00, 0x00] (.mov .d (.reg .rsi) (.imm 2)),
   encoding [0xe8, 0xa5, 0xf6, 0xff, 0xff] (.call (.rel (-2395))),
   encoding [0x48, 0x85, 0xc0] (.bin .test .q (.reg .rax) (.reg .rax)),
   encoding [0x0f, 0x84, 0x21, 0x01, 0x00, 0x00] (.jcc .e (289)),
   encoding [0x48, 0x83, 0x38, 0x02] (.bin .cmp .q (.mem {base := some .rax, disp := 0}) (.imm 2)),
   encoding [0x0f, 0x85, 0x17, 0x01, 0x00, 0x00] (.jcc .ne (279)),
   encoding [0x48, 0x89, 0x44, 0x24, 0x08] (.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax)),
   encoding [0x49, 0x8d, 0x7f, 0x40] (.lea .q .rdi {base := some .r15, disp := 64}),
   encoding [0xbe, 0x08, 0x00, 0x00, 0x00] (.mov .d (.reg .rsi) (.imm 8)),
   encoding [0xe8, 0xcf, 0xc7, 0xff, 0xff] (.call (.rel (-14385))),
   encoding [0x48, 0x89, 0xc2] (.mov .q (.reg .rdx) (.reg .rax)),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x49, 0x8d, 0xb7, 0xb0, 0x00, 0x00, 0x00] (.lea .q .rsi {base := some .r15, disp := 176}),
   encoding [0xb9, 0x03, 0x00, 0x00, 0x00] (.mov .d (.reg .rcx) (.imm 3)),
   encoding [0xe8, 0x88, 0xe4, 0xff, 0xff] (.call (.rel (-7032))),
   encoding [0x48, 0x85, 0xc0] (.bin .test .q (.reg .rax) (.reg .rax)),
   encoding [0x0f, 0x84, 0xe4, 0x00, 0x00, 0x00] (.jcc .e (228)),
   encoding [0x48, 0x89, 0xc3] (.mov .q (.reg .rbx) (.reg .rax)),
   encoding [0x45, 0x31, 0xf6] (.bin .xor .d (.reg .r14) (.reg .r14)),
   encoding [0x80, 0x7b, 0x7e, 0x01] (.bin .cmp .b (.mem {base := some .rbx, disp := 126}) (.imm 1)),
   encoding [0x75, 0x20] (.jcc .ne (32)),
   encoding [0x0f, 0xb6, 0x43, 0x7f] (.movx .zero .d .b .rax (.mem {base := some .rbx, disp := 127})),
   encoding [0x48, 0x69, 0xc0, 0x38, 0x07, 0x00, 0x00] (.imulr .q .rax (.reg .rax) (some 1848)),
   encoding [0x49, 0x8b, 0x4f, 0x08] (.mov .q (.reg .rcx) (.mem {base := some .r15, disp := 8})),
   encoding [0x48, 0x8d, 0x84, 0x01, 0xb0, 0xa1, 0x03, 0x00] (.lea .q .rax {base := some .rcx, index := some .rax, scale := .s1, disp := 238000}),
   encoding [0x48, 0x83, 0x78, 0x20, 0x00] (.bin .cmp .q (.mem {base := some .rax, disp := 32}) (.imm 0)),
   encoding [0x4c, 0x0f, 0x45, 0xf0] (.cmov .ne .q .r14 (.reg .rax)),
   encoding [0x4d, 0x8d, 0xaf, 0xe0, 0x5c, 0x00, 0x00] (.lea .q .r13 {base := some .r15, disp := 23776}),
   encoding [0x4d, 0x03, 0x6d, 0x08] (.bin .add .q (.reg .r13) (.mem {base := some .r13, disp := 8})),
   encoding [0x48, 0x8b, 0x44, 0x24, 0x08] (.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8})),
   encoding [0x48, 0x89, 0xc5] (.mov .q (.reg .rbp) (.reg .rax)),
   encoding [0x4c, 0x29, 0xed] (.bin .sub .q (.reg .rbp) (.reg .r13)),
   encoding [0x48, 0xc1, 0xed, 0x05] (.shift .shr .q (.reg .rbp) (.imm8 5)),
   encoding [0x4c, 0x8b, 0x60, 0x18] (.mov .q (.reg .r12) (.mem {base := some .rax, disp := 24})),
   encoding [0x49, 0x01, 0xec] (.bin .add .q (.reg .r12) (.reg .rbp)),
   encoding [0x48, 0xff, 0xc5] (.un .inc .q (.reg .rbp)),
   encoding [0x4c, 0x39, 0xe5] (.bin .cmp .q (.reg .rbp) (.reg .r12)),
   encoding [0x73, 0x2c] (.jcc .ae (44)),
   encoding [0x48, 0x89, 0xee] (.mov .q (.reg .rsi) (.reg .rbp)),
   encoding [0x48, 0xc1, 0xe6, 0x05] (.shift .shl .q (.reg .rsi) (.imm8 5)),
   encoding [0x4c, 0x01, 0xee] (.bin .add .q (.reg .rsi) (.reg .r13)),
   encoding [0x48, 0x03, 0x6e, 0x18] (.bin .add .q (.reg .rbp) (.mem {base := some .rsi, disp := 24})),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x48, 0x89, 0xda] (.mov .q (.reg .rdx) (.reg .rbx)),
   encoding [0x4c, 0x89, 0xf1] (.mov .q (.reg .rcx) (.reg .r14)),
   encoding [0x31, 0xc0] (.bin .xor .d (.reg .rax) (.reg .rax)),
   encoding [0x45, 0x31, 0xc0] (.bin .xor .d (.reg .r8) (.reg .r8)),
   encoding [0x45, 0x31, 0xc9] (.bin .xor .d (.reg .r9) (.reg .r9)),
   encoding [0x45, 0x31, 0xd2] (.bin .xor .d (.reg .r10) (.reg .r10)),
   encoding [0x45, 0x31, 0xdb] (.bin .xor .d (.reg .r11) (.reg .r11)),
   encoding [0xe8, 0x30, 0xfd, 0xff, 0xff] (.call (.rel (-720))),
   encoding [0xeb, 0xcf] (.jmp (.rel (-49))),
   encoding [0x0f, 0xb6, 0x83, 0x8a, 0x00, 0x00, 0x00] (.movx .zero .d .b .rax (.mem {base := some .rbx, disp := 138})),
   encoding [0x85, 0xc0] (.bin .test .d (.reg .rax) (.reg .rax)),
   encoding [0x75, 0x22] (.jcc .ne (34)),
   encoding [0x48, 0x8b, 0x04, 0x24] (.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 0})),
   encoding [0xb9, 0x05, 0x00, 0x00, 0x00] (.mov .d (.reg .rcx) (.imm 5)),
   encoding [0x48, 0x39, 0xc8] (.bin .cmp .q (.reg .rax) (.reg .rcx)),
   encoding [0x48, 0x0f, 0x43, 0xc1] (.cmov .ae .q .rax (.reg .rcx)),
   encoding [0xb9, 0x01, 0x00, 0x00, 0x00] (.mov .d (.reg .rcx) (.imm 1)),
   encoding [0x48, 0x85, 0xc0] (.bin .test .q (.reg .rax) (.reg .rax)),
   encoding [0x48, 0x0f, 0x44, 0xc1] (.cmov .e .q .rax (.reg .rcx)),
   encoding [0x88, 0x83, 0x8a, 0x00, 0x00, 0x00] (.mov .b (.mem {base := some .rbx, disp := 138}) (.reg .rax)),
   encoding [0x0f, 0xb6, 0x8b, 0x89, 0x00, 0x00, 0x00] (.movx .zero .d .b .rcx (.mem {base := some .rbx, disp := 137})),
   encoding [0xff, 0xc1] (.un .inc .d (.reg .rcx)),
   encoding [0x88, 0x8b, 0x89, 0x00, 0x00, 0x00] (.mov .b (.mem {base := some .rbx, disp := 137}) (.reg .rcx)),
   encoding [0x39, 0xc1] (.bin .cmp .d (.reg .rcx) (.reg .rax)),
   encoding [0x72, 0x12] (.jcc .b (18)),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x48, 0x89, 0xde] (.mov .q (.reg .rsi) (.reg .rbx)),
   encoding [0xba, 0x01, 0x00, 0x00, 0x00] (.mov .d (.reg .rdx) (.imm 1)),
   encoding [0xe8, 0xbe, 0xf0, 0xff, 0xff] (.call (.rel (-3906))),
   encoding [0xeb, 0x11] (.jmp (.rel (17))),
   encoding [0x49, 0x8b, 0x47, 0x18] (.mov .q (.reg .rax) (.mem {base := some .r15, disp := 24})),
   encoding [0x48, 0x05, 0xe8, 0x03, 0x00, 0x00] (.bin .add .q (.reg .rax) (.imm 1000)),
   encoding [0x48, 0x89, 0x83, 0x80, 0x00, 0x00, 0x00] (.mov .q (.mem {base := some .rbx, disp := 128}) (.reg .rax)),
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
  [0, 1, 2, 4, 6, 8, 10, 14, 17, 22, 28, 33, 38, 41, 44, 49, 52, 58, 62, 65, 70, 75, 78, 84, 88, 94, 99, 103, 108, 113, 116, 119, 126, 131, 136, 139, 145, 148, 151, 155, 157, 161, 168, 172, 180, 185, 189, 196, 200, 205, 208, 211, 215, 219, 222, 225, 228, 230, 233, 237, 240, 244, 247, 250, 253, 255, 258, 261, 264, 267, 272, 274, 281, 283, 285, 289, 294, 297, 301, 306, 309, 313, 319, 326, 328, 334, 336, 338, 341, 344, 349, 354, 356, 360, 366, 373, 377, 379, 381, 383, 385, 386, 387]
abbrev Site := Fin 103
def sitePC (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 offsets[i.val]!
def instructionAt (i : Site) : Instr := instructions[i.val]!
def memoryImage (base : Address) (m : Mem) : List UInt8 :=
  (List.range Image.x86_64.length).map (fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i)))
def ImageLoaded (base : Address) (m : Mem) : Prop := memoryImage base m = Image.x86_64
def fetch (base : Address) (s : Cpu) : Option Instr :=
  let off := (s.rip - base).toNat
  if off ∈ offsets then decode ((memoryImage base s.mem).drop off) else none

end Discv5.OnNodes.X86_64
