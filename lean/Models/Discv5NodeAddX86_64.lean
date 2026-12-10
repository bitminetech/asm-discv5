import X86.Semantics
import Models.Discv5NodeAddX86_64Image
import Reference.Discv5NodeAdd
import Proofs.Baseline

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline
private def ea (base : GPR) (disp : Address) : Ea := {base := some base, disp}
private def mem (base : GPR) (disp : Address) : Operand := .mem (ea base disp)
private def encoding (bytes : List UInt8) (op : Op) : List UInt8 × Instr := (bytes, ⟨op,bytes.length⟩)

def encodings : List (List UInt8 × Instr) :=
  [
   encoding [0x53] (.push .q (.reg .rbx)),
   encoding [0x55] (.push .q (.reg .rbp)),
   encoding [0x41, 0x54] (.push .q (.reg .r12)),
   encoding [0x41, 0x55] (.push .q (.reg .r13)),
   encoding [0x41, 0x56] (.push .q (.reg .r14)),
   encoding [0x41, 0x57] (.push .q (.reg .r15)),
   encoding [0x48, 0x83, 0xec, 0x28] (.bin .sub .q (.reg .rsp) (.imm 40)),
   encoding [0x49, 0x89, 0xff] (.mov .q (.reg .r15) (.reg .rdi)),
   encoding [0x48, 0x89, 0xf3] (.mov .q (.reg .rbx) (.reg .rsi)),
   encoding [0x48, 0x89, 0xd5] (.mov .q (.reg .rbp) (.reg .rdx)),
   encoding [0x48, 0x89, 0xdf] (.mov .q (.reg .rdi) (.reg .rbx)),
   encoding [0x48, 0x89, 0xe6] (.mov .q (.reg .rsi) (.reg .rsp)),
   encoding [0xe8, 0xae, 0xf8, 0xff, 0xff] (.call (.rel (-1874))),
   encoding [0x48, 0x85, 0xc0] (.bin .test .q (.reg .rax) (.reg .rax)),
   encoding [0x0f, 0x84, 0x87, 0x01, 0x00, 0x00] (.jcc .e (391)),
   encoding [0x49, 0x8b, 0x7f, 0x08] (.mov .q (.reg .rdi) (mem .r15 8)),
   encoding [0x48, 0x83, 0xc7, 0x48] (.bin .add .q (.reg .rdi) (.imm 72)),
   encoding [0x48, 0x89, 0xde] (.mov .q (.reg .rsi) (.reg .rbx)),
   encoding [0xba, 0x20, 0x00, 0x00, 0x00] (.mov .d (.reg .rdx) (.imm 32)),
   encoding [0xe8, 0x80, 0xde, 0xff, 0xff] (.call (.rel (-8576))),
   encoding [0x48, 0x89, 0xc1] (.mov .q (.reg .rcx) (.reg .rax)),
   encoding [0x31, 0xc0] (.bin .xor .d (.reg .rax) (.reg .rax)),
   encoding [0x48, 0x85, 0xc9] (.bin .test .q (.reg .rcx) (.reg .rcx)),
   encoding [0x0f, 0x85, 0x64, 0x01, 0x00, 0x00] (.jcc .ne (356)),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x48, 0x89, 0xde] (.mov .q (.reg .rsi) (.reg .rbx)),
   encoding [0xe8, 0x77, 0xfc, 0xff, 0xff] (.call (.rel (-905))),
   encoding [0x49, 0x89, 0xc4] (.mov .q (.reg .r12) (.reg .rax)),
   encoding [0x4d, 0x85, 0xe4] (.bin .test .q (.reg .r12) (.reg .r12)),
   encoding [0x74, 0x37] (.jcc .e (55)),
   encoding [0x48, 0x8b, 0x4b, 0x48] (.mov .q (.reg .rcx) (mem .rbx 72)),
   encoding [0x49, 0x3b, 0x4c, 0x24, 0x70] (.bin .cmp .q (.reg .rcx) (mem .r12 112)),
   encoding [0x0f, 0x86, 0x42, 0x01, 0x00, 0x00] (.jcc .be (322)),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x48, 0x89, 0xe6] (.mov .q (.reg .rsi) (.reg .rsp)),
   encoding [0x41, 0x0f, 0xb6, 0x54, 0x24, 0x69] (.movx .zero .d .b .rdx (mem .r12 105)),
   encoding [0x4c, 0x89, 0xe1] (.mov .q (.reg .rcx) (.reg .r12)),
   encoding [0xe8, 0x3c, 0xfe, 0xff, 0xff] (.call (.rel (-452))),
   encoding [0x48, 0x89, 0xc1] (.mov .q (.reg .rcx) (.reg .rax)),
   encoding [0x4c, 0x89, 0xe0] (.mov .q (.reg .rax) (.reg .r12)),
   encoding [0x48, 0x85, 0xc9] (.bin .test .q (.reg .rcx) (.reg .rcx)),
   encoding [0x0f, 0x84, 0x1f, 0x01, 0x00, 0x00] (.jcc .e (287)),
   encoding [0xe9, 0xb9, 0x00, 0x00, 0x00] (.jmp (.rel (185))),
   encoding [0x49, 0x8b, 0x7f, 0x08] (.mov .q (.reg .rdi) (mem .r15 8)),
   encoding [0x48, 0x89, 0xde] (.mov .q (.reg .rsi) (.reg .rbx)),
   encoding [0xe8, 0xec, 0xfb, 0xff, 0xff] (.call (.rel (-1044))),
   encoding [0x49, 0x89, 0xc5] (.mov .q (.reg .r13) (.reg .rax)),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x48, 0x89, 0xe6] (.mov .q (.reg .rsi) (.reg .rsp)),
   encoding [0x4c, 0x89, 0xea] (.mov .q (.reg .rdx) (.reg .r13)),
   encoding [0x31, 0xc9] (.bin .xor .d (.reg .rcx) (.reg .rcx)),
   encoding [0xe8, 0x09, 0xfe, 0xff, 0xff] (.call (.rel (-503))),
   encoding [0x48, 0x85, 0xc0] (.bin .test .q (.reg .rax) (.reg .rax)),
   encoding [0x0f, 0x84, 0xf2, 0x00, 0x00, 0x00] (.jcc .e (242)),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x4c, 0x89, 0xee] (.mov .q (.reg .rsi) (.reg .r13)),
   encoding [0xba, 0x01, 0x00, 0x00, 0x00] (.mov .d (.reg .rdx) (.imm 1)),
   encoding [0xe8, 0x70, 0xfc, 0xff, 0xff] (.call (.rel (-912))),
   encoding [0x49, 0x89, 0xd4] (.mov .q (.reg .r12) (.reg .rdx)),
   encoding [0x48, 0x83, 0xf8, 0x10] (.bin .cmp .q (.reg .rax) (.imm 16)),
   encoding [0x73, 0x08] (.jcc .ae (8)),
   encoding [0x41, 0xbe, 0x01, 0x00, 0x00, 0x00] (.mov .d (.reg .r14) (.imm 1)),
   encoding [0xeb, 0x22] (.jmp (.rel (34))),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x4c, 0x89, 0xee] (.mov .q (.reg .rsi) (.reg .r13)),
   encoding [0xba, 0x02, 0x00, 0x00, 0x00] (.mov .d (.reg .rdx) (.imm 2)),
   encoding [0xe8, 0x4f, 0xfc, 0xff, 0xff] (.call (.rel (-945))),
   encoding [0x49, 0x89, 0xd4] (.mov .q (.reg .r12) (.reg .rdx)),
   encoding [0x48, 0x83, 0xf8, 0x0a] (.bin .cmp .q (.reg .rax) (.imm 10)),
   encoding [0x72, 0x03] (.jcc .b (3)),
   encoding [0x49, 0x89, 0xcc] (.mov .q (.reg .r12) (.reg .rcx)),
   encoding [0x41, 0xbe, 0x02, 0x00, 0x00, 0x00] (.mov .d (.reg .r14) (.imm 2)),
   encoding [0x31, 0xc0] (.bin .xor .d (.reg .rax) (.reg .rax)),
   encoding [0x4d, 0x85, 0xe4] (.bin .test .q (.reg .r12) (.reg .r12)),
   encoding [0x0f, 0x84, 0xa4, 0x00, 0x00, 0x00] (.jcc .e (164)),
   encoding [0x4c, 0x89, 0xe7] (.mov .q (.reg .rdi) (.reg .r12)),
   encoding [0xbe, 0xc0, 0x01, 0x00, 0x00] (.mov .d (.reg .rsi) (.imm 448)),
   encoding [0xe8, 0x95, 0xdd, 0xff, 0xff] (.call (.rel (-8811))),
   encoding [0x45, 0x88, 0x74, 0x24, 0x68] (.mov .b (mem .r12 104) (.reg .r14)),
   encoding [0x45, 0x88, 0x6c, 0x24, 0x69] (.mov .b (mem .r12 105) (.reg .r13)),
   encoding [0x49, 0x8b, 0x47, 0x18] (.mov .q (.reg .rax) (mem .r15 24)),
   encoding [0x49, 0x89, 0x44, 0x24, 0x78] (.mov .q (mem .r12 120) (.reg .rax)),
   encoding [0x49, 0x89, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00] (.mov .q (mem .r12 128) (.reg .rax)),
   encoding [0x49, 0x8b, 0x4f, 0x08] (.mov .q (.reg .rcx) (mem .r15 8)),
   encoding [0x48, 0x83, 0xb9, 0xa8, 0x00, 0x00, 0x00, 0x00] (.bin .cmp .q (mem .rcx 168) (.imm 0)),
   encoding [0x75, 0x0d] (.jcc .ne (13)),
   encoding [0x48, 0x05, 0xe8, 0x03, 0x00, 0x00] (.bin .add .q (.reg .rax) (.imm 1000)),
   encoding [0x48, 0x89, 0x81, 0xa8, 0x00, 0x00, 0x00] (.mov .q (mem .rcx 168) (.reg .rax)),
   encoding [0x4c, 0x89, 0xe7] (.mov .q (.reg .rdi) (.reg .r12)),
   encoding [0x48, 0x89, 0xde] (.mov .q (.reg .rsi) (.reg .rbx)),
   encoding [0xba, 0x20, 0x00, 0x00, 0x00] (.mov .d (.reg .rdx) (.imm 32)),
   encoding [0xe8, 0x3f, 0xdd, 0xff, 0xff] (.call (.rel (-8897))),
   encoding [0x49, 0x8d, 0x7c, 0x24, 0x20] (.lea .q .rdi (ea .r12 32)),
   encoding [0x48, 0x8d, 0x73, 0x20] (.lea .q .rsi (ea .rbx 32)),
   encoding [0xba, 0x21, 0x00, 0x00, 0x00] (.mov .d (.reg .rdx) (.imm 33)),
   encoding [0xe8, 0x2c, 0xdd, 0xff, 0xff] (.call (.rel (-8916))),
   encoding [0x49, 0x8d, 0x7c, 0x24, 0x48] (.lea .q .rdi (ea .r12 72)),
   encoding [0x48, 0x89, 0xe6] (.mov .q (.reg .rsi) (.reg .rsp)),
   encoding [0xba, 0x20, 0x00, 0x00, 0x00] (.mov .d (.reg .rdx) (.imm 32)),
   encoding [0xe8, 0x1a, 0xdd, 0xff, 0xff] (.call (.rel (-8934))),
   encoding [0x48, 0x8b, 0x43, 0x48] (.mov .q (.reg .rax) (mem .rbx 72)),
   encoding [0x49, 0x89, 0x44, 0x24, 0x70] (.mov .q (mem .r12 112) (.reg .rax)),
   encoding [0x48, 0x8b, 0x55, 0x10] (.mov .q (.reg .rdx) (mem .rbp 16)),
   encoding [0x49, 0x89, 0x94, 0x24, 0x88, 0x00, 0x00, 0x00] (.mov .q (mem .r12 136) (.reg .rdx)),
   encoding [0x48, 0x8b, 0x75, 0x08] (.mov .q (.reg .rsi) (mem .rbp 8)),
   encoding [0x48, 0x01, 0xee] (.bin .add .q (.reg .rsi) (.reg .rbp)),
   encoding [0x49, 0x8d, 0xbc, 0x24, 0x90, 0x00, 0x00, 0x00] (.lea .q .rdi (ea .r12 144)),
   encoding [0xe8, 0xf1, 0xdc, 0xff, 0xff] (.call (.rel (-8975))),
   encoding [0x4c, 0x89, 0xe0] (.mov .q (.reg .rax) (.reg .r12)),
   encoding [0x48, 0x83, 0xc4, 0x28] (.bin .add .q (.reg .rsp) (.imm 40)),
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

def offsets : List Nat := [0, 1, 2, 4, 6, 8, 10, 14, 17, 20, 23, 26, 29, 34, 37, 43, 47, 51, 54, 59, 64, 67, 69, 72, 78, 81, 84, 89, 92, 95, 97, 101, 106, 112, 115, 118, 124, 127, 132, 135, 138, 141, 147, 152, 156, 159, 164, 167, 170, 173, 176, 178, 183, 186, 192, 195, 198, 203, 208, 211, 215, 217, 223, 225, 228, 231, 236, 241, 244, 248, 250, 253, 259, 261, 264, 270, 273, 278, 283, 288, 293, 297, 302, 310, 314, 322, 324, 330, 337, 340, 343, 348, 353, 358, 362, 367, 372, 377, 380, 385, 390, 394, 399, 403, 411, 415, 418, 426, 431, 434, 438, 440, 442, 444, 446, 447, 448]
abbrev Site := Fin 117
def sitePC (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 offsets[i.val]!
def instructionAt (i : Site) : Instr := instructions[i.val]!
def memoryImage (base : Address) (m : Mem) : List UInt8 :=
  (List.range Image.x86_64.length).map (fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i)))
def ImageLoaded (base : Address) (m : Mem) : Prop := memoryImage base m = Image.x86_64
def fetch (base : Address) (s : Cpu) : Option Instr :=
  let off := (s.rip - base).toNat
  if off ∈ offsets then decode ((memoryImage base s.mem).drop off) else none

end Discv5.NodeAdd.X86_64
