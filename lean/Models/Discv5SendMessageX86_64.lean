import X86.Semantics
import Models.Discv5SendMessageImage
import Proofs.Baseline

namespace Discv5.SendMessage.X86_64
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
   encoding [0x48, 0x83, 0xec, 0x18] (.bin .sub .q (.reg .rsp) (.imm 24)),
   encoding [0x49, 0x89, 0xff] (.mov .q (.reg .r15) (.reg .rdi)),
   encoding [0x48, 0x89, 0xf3] (.mov .q (.reg .rbx) (.reg .rsi)),
   encoding [0x48, 0x89, 0xd5] (.mov .q (.reg .rbp) (.reg .rdx)),
   encoding [0x4d, 0x8b, 0x77, 0x08] (.mov .q (.reg .r14) (mem .r15 8)),
   encoding [0x4d, 0x8d, 0xaf, 0xb0, 0x04, 0x00, 0x00] (.lea .q .r13 (ea .r15 1200)),
   encoding [0x49, 0xc7, 0x45, 0x20, 0x00, 0x00, 0x00, 0x00] (.mov .q (mem .r13 32) (.imm 0)),
   encoding [0x4c, 0x89, 0xf7] (.mov .q (.reg .rdi) (.reg .r14)),
   encoding [0x49, 0x8d, 0x75, 0x00] (.lea .q .rsi (ea .r13 0)),
   encoding [0xba, 0x10, 0x00, 0x00, 0x00] (.mov .d (.reg .rdx) (.imm 16)),
   encoding [0xe8, 0xe5, 0xdd, 0xff, 0xff] (.call (.rel (-8731))),
   encoding [0x49, 0x8d, 0x7d, 0x28] (.lea .q .rdi (ea .r13 40)),
   encoding [0x49, 0x8d, 0x76, 0x48] (.lea .q .rsi (ea .r14 72)),
   encoding [0xba, 0x20, 0x00, 0x00, 0x00] (.mov .d (.reg .rdx) (.imm 32)),
   encoding [0xe8, 0x73, 0xdb, 0xff, 0xff] (.call (.rel (-9357))),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x48, 0x89, 0xde] (.mov .q (.reg .rsi) (.reg .rbx)),
   encoding [0x48, 0x89, 0xea] (.mov .q (.reg .rdx) (.reg .rbp)),
   encoding [0xe8, 0x15, 0xf6, 0xff, 0xff] (.call (.rel (-2539))),
   encoding [0x49, 0x89, 0xc4] (.mov .q (.reg .r12) (.reg .rax)),
   encoding [0x4d, 0x85, 0xe4] (.bin .test .q (.reg .r12) (.reg .r12)),
   encoding [0x74, 0x4f] (.jcc .e 79),
   encoding [0x49, 0x8b, 0x74, 0x24, 0x68] (.mov .q (.reg .rsi) (mem .r12 104)),
   encoding [0x48, 0xff, 0xc6] (.un .inc .q (.reg .rsi)),
   encoding [0x49, 0x89, 0x74, 0x24, 0x68] (.mov .q (mem .r12 104) (.reg .rsi)),
   encoding [0x49, 0x8b, 0x47, 0x18] (.mov .q (.reg .rax) (mem .r15 24)),
   encoding [0x48, 0xff, 0xc0] (.un .inc .q (.reg .rax)),
   encoding [0x49, 0x89, 0x44, 0x24, 0x40] (.mov .q (mem .r12 64) (.reg .rax)),
   encoding [0x49, 0x8d, 0x7d, 0x10] (.lea .q .rdi (ea .r13 16)),
   encoding [0xba, 0x04, 0x00, 0x00, 0x00] (.mov .d (.reg .rdx) (.imm 4)),
   encoding [0xe8, 0xe6, 0xdb, 0xff, 0xff] (.call (.rel (-9242))),
   encoding [0x4c, 0x89, 0xf7] (.mov .q (.reg .rdi) (.reg .r14)),
   encoding [0x49, 0x8d, 0x75, 0x14] (.lea .q .rsi (ea .r13 20)),
   encoding [0xba, 0x08, 0x00, 0x00, 0x00] (.mov .d (.reg .rdx) (.imm 8)),
   encoding [0xe8, 0x85, 0xdd, 0xff, 0xff] (.call (.rel (-8827))),
   encoding [0x49, 0x8d, 0x44, 0x24, 0x48] (.lea .q .rax (ea .r12 72)),
   encoding [0x48, 0x89, 0x04, 0x24] (.mov .q (mem .rsp 0) (.reg .rax)),
   encoding [0x49, 0x8d, 0x87, 0x60, 0x15, 0x00, 0x00] (.lea .q .rax (ea .r15 5472)),
   encoding [0x48, 0x89, 0x44, 0x24, 0x08] (.mov .q (mem .rsp 8) (.reg .rax)),
   encoding [0xeb, 0x68] (.jmp (.rel 104)),
   encoding [0x4c, 0x89, 0xf7] (.mov .q (.reg .rdi) (.reg .r14)),
   encoding [0x49, 0x8d, 0x75, 0x10] (.lea .q .rsi (ea .r13 16)),
   encoding [0xba, 0x0c, 0x00, 0x00, 0x00] (.mov .d (.reg .rdx) (.imm 12)),
   encoding [0xe8, 0x5d, 0xdd, 0xff, 0xff] (.call (.rel (-8867))),
   encoding [0x4c, 0x89, 0xf7] (.mov .q (.reg .rdi) (.reg .r14)),
   encoding [0x49, 0x8d, 0xb7, 0x08, 0x33, 0x00, 0x00] (.lea .q .rsi (ea .r15 13064)),
   encoding [0xba, 0x10, 0x00, 0x00, 0x00] (.mov .d (.reg .rdx) (.imm 16)),
   encoding [0xe8, 0x49, 0xdd, 0xff, 0xff] (.call (.rel (-8887))),
   encoding [0x4d, 0x8d, 0xa7, 0x28, 0x33, 0x00, 0x00] (.lea .q .r12 (ea .r15 13096)),
   encoding [0x49, 0xc7, 0x44, 0x24, 0x10, 0x04, 0x00, 0x00, 0x00] (.mov .q (mem .r12 16) (.imm 4)),
   encoding [0x49, 0xc7, 0x04, 0x24, 0x30, 0x00, 0x00, 0x00] (.mov .q (mem .r12 0) (.imm 48)),
   encoding [0x49, 0xc7, 0x44, 0x24, 0x08, 0x18, 0x00, 0x00, 0x00] (.mov .q (mem .r12 8) (.imm 24)),
   encoding [0x4c, 0x89, 0xf7] (.mov .q (.reg .rdi) (.reg .r14)),
   encoding [0x49, 0x8d, 0x74, 0x24, 0x18] (.lea .q .rsi (ea .r12 24)),
   encoding [0xba, 0x04, 0x00, 0x00, 0x00] (.mov .d (.reg .rdx) (.imm 4)),
   encoding [0xe8, 0x16, 0xdd, 0xff, 0xff] (.call (.rel (-8938))),
   encoding [0x49, 0x8d, 0x87, 0x08, 0x33, 0x00, 0x00] (.lea .q .rax (ea .r15 13064)),
   encoding [0x48, 0x89, 0x04, 0x24] (.mov .q (mem .rsp 0) (.reg .rax)),
   encoding [0x4c, 0x89, 0x64, 0x24, 0x08] (.mov .q (mem .rsp 8) (.reg .r12)),
   encoding [0x4d, 0x8d, 0x87, 0x78, 0x1a, 0x00, 0x00] (.lea .q .r8 (ea .r15 6776)),
   encoding [0x49, 0xc7, 0x40, 0x10, 0x00, 0x00, 0x00, 0x00] (.mov .q (mem .r8 16) (.imm 0)),
   encoding [0x49, 0xc7, 0x00, 0x18, 0x05, 0x00, 0x00] (.mov .q (mem .r8 0) (.imm 1304)),
   encoding [0x49, 0xc7, 0x40, 0x08, 0x18, 0x00, 0x00, 0x00] (.mov .q (mem .r8 8) (.imm 24)),
   encoding [0x4c, 0x89, 0xef] (.mov .q (.reg .rdi) (.reg .r13)),
   encoding [0x48, 0x89, 0xde] (.mov .q (.reg .rsi) (.reg .rbx)),
   encoding [0x48, 0x8b, 0x14, 0x24] (.mov .q (.reg .rdx) (mem .rsp 0)),
   encoding [0x48, 0x8b, 0x4c, 0x24, 0x08] (.mov .q (.reg .rcx) (mem .rsp 8)),
   encoding [0xe8, 0x64, 0xe8, 0xff, 0xff] (.call (.rel (-6044))),
   encoding [0x48, 0x85, 0xc0] (.bin .test .q (.reg .rax) (.reg .rax)),
   encoding [0x75, 0x0b] (.jcc .ne 11),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x48, 0x89, 0xee] (.mov .q (.reg .rsi) (.reg .rbp)),
   encoding [0xe8, 0x24, 0xf4, 0xff, 0xff] (.call (.rel (-3036))),
   encoding [0x49, 0x8d, 0x45, 0x10] (.lea .q .rax (ea .r13 16)),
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
  [0, 1, 2, 4, 6, 8, 10, 14, 17, 20, 23, 27, 34, 42, 45, 49,
   54, 59, 63, 67, 72, 77, 80, 83, 86, 91, 94, 97, 99, 104, 107, 112,
   116, 119, 124, 128, 133, 138, 141, 145, 150, 155, 160, 164, 171, 176, 178, 181,
   185, 190, 195, 198, 205, 210, 215, 222, 231, 239, 248, 251, 256, 261, 266, 273,
   277, 282, 289, 297, 304, 312, 315, 318, 322, 327, 332, 335, 337, 340, 343, 348,
   352, 356, 358, 360, 362, 364, 365, 366]
abbrev Site := Fin 88
def sitePC (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 offsets[i.val]!
def instructionAt (i : Site) : Instr := instructions[i.val]!
def memoryImage (base : Address) (m : Mem) : List UInt8 :=
  (List.range Image.x86_64.length).map (fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i)))
def ImageLoaded (base : Address) (m : Mem) : Prop := memoryImage base m = Image.x86_64
def fetch (base : Address) (s : Cpu) : Option Instr :=
  let off := (s.rip - base).toNat
  if off ∈ offsets then decode ((memoryImage base s.mem).drop off) else none

end Discv5.SendMessage.X86_64
