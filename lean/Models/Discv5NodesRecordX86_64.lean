import X86.Semantics
import Models.Discv5NodesRecordImage
import Proofs.Baseline

namespace Discv5.NodesRecord.X86_64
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
   encoding [0x49, 0x89, 0xcc] (.mov .q (.reg .r12) (.reg .rcx)),
   encoding [0x48, 0x83, 0x3b, 0x02] (.bin .cmp .q (mem .rbx 0) (.imm 2)),
   encoding [0x0f, 0x85, 0x89, 0x01, 0x00, 0x00] (.jcc .ne 393),
   encoding [0x48, 0x8b, 0x4b, 0x10] (.mov .q (.reg .rcx) (mem .rbx 16)),
   encoding [0x41, 0xbe, 0x01, 0x00, 0x00, 0x00] (.mov .d (.reg .r14) (.imm 1)),
   encoding [0x48, 0x83, 0xf9, 0x37] (.bin .cmp .q (.reg .rcx) (.imm 55)),
   encoding [0x76, 0x0f] (.jcc .be 15),
   encoding [0x4c, 0x0f, 0xbd, 0xf1] (.bitcnt .bsr .q .r14 (.reg .rcx)),
   encoding [0x49, 0x83, 0xc6, 0x08] (.bin .add .q (.reg .r14) (.imm 8)),
   encoding [0x49, 0xc1, 0xee, 0x03] (.shift .shr .q (.reg .r14) (.imm8 3)),
   encoding [0x49, 0xff, 0xc6] (.un .inc .q (.reg .r14)),
   encoding [0x4a, 0x8d, 0x04, 0x31] (.lea .q .rax {base := some .rcx, index := some .r14, disp := 0}),
   encoding [0x48, 0x3d, 0x2c, 0x01, 0x00, 0x00] (.bin .cmp .q (.reg .rax) (.imm 300)),
   encoding [0x0f, 0x87, 0x5a, 0x01, 0x00, 0x00] (.jcc .a 346),
   encoding [0x48, 0x89, 0x04, 0x24] (.mov .q (mem .rsp 0) (.reg .rax)),
   encoding [0x4d, 0x8d, 0xaf, 0xc0, 0x29, 0x00, 0x00] (.lea .q .r13 (ea .r15 10688)),
   encoding [0x49, 0x89, 0x45, 0x10] (.mov .q (mem .r13 16) (.reg .rax)),
   encoding [0x49, 0xc7, 0x45, 0x00, 0x48, 0x01, 0x00, 0x00] (.mov .q (mem .r13 0) (.imm 328)),
   encoding [0x49, 0xc7, 0x45, 0x08, 0x18, 0x00, 0x00, 0x00] (.mov .q (mem .r13 8) (.imm 24)),
   encoding [0x48, 0x8b, 0x73, 0x08] (.mov .q (.reg .rsi) (mem .rbx 8)),
   encoding [0x49, 0x8d, 0xb4, 0x37, 0xc0, 0x24, 0x00, 0x00] (.lea .q .rsi {base := some .r15, index := some .rsi, disp := 9408}),
   encoding [0x4c, 0x29, 0xf6] (.bin .sub .q (.reg .rsi) (.reg .r14)),
   encoding [0x49, 0x8d, 0x7d, 0x18] (.lea .q .rdi (ea .r13 24)),
   encoding [0x48, 0x8b, 0x14, 0x24] (.mov .q (.reg .rdx) (mem .rsp 0)),
   encoding [0xe8, 0xe2, 0xc8, 0xff, 0xff] (.call (.rel (-14110))),
   encoding [0x49, 0x8d, 0xb7, 0xe0, 0x34, 0x00, 0x00] (.lea .q .rsi (ea .r15 13536)),
   encoding [0x48, 0xc7, 0x06, 0x00, 0x28, 0x00, 0x00] (.mov .q (mem .rsi 0) (.imm 10240)),
   encoding [0x4c, 0x89, 0xef] (.mov .q (.reg .rdi) (.reg .r13)),
   encoding [0x49, 0x8d, 0x97, 0xd8, 0x08, 0x00, 0x00] (.lea .q .rdx (ea .r15 2264)),
   encoding [0xe8, 0x85, 0xcc, 0xff, 0xff] (.call (.rel (-13179))),
   encoding [0x48, 0x85, 0xc0] (.bin .test .q (.reg .rax) (.reg .rax)),
   encoding [0x0f, 0x85, 0xf9, 0x00, 0x00, 0x00] (.jcc .ne 249),
   encoding [0x49, 0x8d, 0xbf, 0xd8, 0x08, 0x00, 0x00] (.lea .q .rdi (ea .r15 2264)),
   encoding [0x49, 0x8d, 0xb7, 0xb8, 0x33, 0x00, 0x00] (.lea .q .rsi (ea .r15 13240)),
   encoding [0xe8, 0xd9, 0xe2, 0xff, 0xff] (.call (.rel (-7463))),
   encoding [0x48, 0x85, 0xc0] (.bin .test .q (.reg .rax) (.reg .rax)),
   encoding [0x0f, 0x84, 0xdd, 0x00, 0x00, 0x00] (.jcc .e 221),
   encoding [0x49, 0x81, 0xbf, 0xb8, 0x33, 0x00, 0x00, 0x00, 0x04, 0x00, 0x00] (.bin .cmp .q (mem .r15 13240) (.imm 1024)),
   encoding [0x0f, 0x86, 0xcc, 0x00, 0x00, 0x00] (.jcc .be 204),
   encoding [0x48, 0x89, 0xef] (.mov .q (.reg .rdi) (.reg .rbp)),
   encoding [0x49, 0x8d, 0xb7, 0xd8, 0x08, 0x00, 0x00] (.lea .q .rsi (ea .r15 2264)),
   encoding [0xe8, 0xd0, 0xc8, 0xff, 0xff] (.call (.rel (-14128))),
   encoding [0x0f, 0xb6, 0x8d, 0x88, 0x00, 0x00, 0x00] (.movx .zero .d .b .rcx (mem .rbp 136)),
   encoding [0x48, 0x8d, 0x95, 0x8c, 0x00, 0x00, 0x00] (.lea .q .rdx (ea .rbp 140)),
   encoding [0x48, 0x85, 0xc9] (.bin .test .q (.reg .rcx) (.reg .rcx)),
   encoding [0x0f, 0x84, 0xa6, 0x00, 0x00, 0x00] (.jcc .e 166),
   encoding [0x44, 0x0f, 0xb7, 0x02] (.movx .zero .d .w .r8 (mem .rdx 0)),
   encoding [0x48, 0x83, 0xc2, 0x02] (.bin .add .q (.reg .rdx) (.imm 2)),
   encoding [0x49, 0x39, 0xc0] (.bin .cmp .q (.reg .r8) (.reg .rax)),
   encoding [0x74, 0x05] (.jcc .e 5),
   encoding [0x48, 0xff, 0xc9] (.un .dec .q (.reg .rcx)),
   encoding [0xeb, 0xe5] (.jmp (.rel (-27))),
   encoding [0x49, 0x8b, 0x7f, 0x08] (.mov .q (.reg .rdi) (mem .r15 8)),
   encoding [0x48, 0x83, 0xc7, 0x48] (.bin .add .q (.reg .rdi) (.imm 72)),
   encoding [0x49, 0x8d, 0xb7, 0xd8, 0x08, 0x00, 0x00] (.lea .q .rsi (ea .r15 2264)),
   encoding [0xba, 0x20, 0x00, 0x00, 0x00] (.mov .d (.reg .rdx) (.imm 32)),
   encoding [0xe8, 0x5e, 0xc8, 0xff, 0xff] (.call (.rel (-14242))),
   encoding [0x48, 0x85, 0xc0] (.bin .test .q (.reg .rax) (.reg .rax)),
   encoding [0x75, 0x76] (.jcc .ne 118),
   encoding [0x4d, 0x8d, 0xaf, 0x70, 0x33, 0x00, 0x00] (.lea .q .r13 (ea .r15 13168)),
   encoding [0x4c, 0x89, 0xef] (.mov .q (.reg .rdi) (.reg .r13)),
   encoding [0x49, 0x8d, 0xb7, 0xd8, 0x08, 0x00, 0x00] (.lea .q .rsi (ea .r15 2264)),
   encoding [0xba, 0x20, 0x00, 0x00, 0x00] (.mov .d (.reg .rdx) (.imm 32)),
   encoding [0xe8, 0x1e, 0xc8, 0xff, 0xff] (.call (.rel (-14306))),
   encoding [0x49, 0x8d, 0x7d, 0x20] (.lea .q .rdi (ea .r13 32)),
   encoding [0x49, 0x8d, 0xb7, 0xf8, 0x08, 0x00, 0x00] (.lea .q .rsi (ea .r15 2296)),
   encoding [0xba, 0x21, 0x00, 0x00, 0x00] (.mov .d (.reg .rdx) (.imm 33)),
   encoding [0xe8, 0x09, 0xc8, 0xff, 0xff] (.call (.rel (-14327))),
   encoding [0x4d, 0x85, 0xe4] (.bin .test .q (.reg .r12) (.reg .r12)),
   encoding [0x74, 0x2b] (.jcc .e 43),
   encoding [0x4c, 0x89, 0xe7] (.mov .q (.reg .rdi) (.reg .r12)),
   encoding [0x4c, 0x89, 0xee] (.mov .q (.reg .rsi) (.reg .r13)),
   encoding [0xe8, 0x59, 0xf3, 0xff, 0xff] (.call (.rel (-3239))),
   encoding [0x48, 0x85, 0xc0] (.bin .test .q (.reg .rax) (.reg .rax)),
   encoding [0x75, 0x1b] (.jcc .ne 27),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0xe8, 0xbc, 0xef, 0xff, 0xff] (.call (.rel (-4164))),
   encoding [0x49, 0xff, 0x44, 0x24, 0x28] (.un .inc .q (mem .r12 40)),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x4c, 0x89, 0xe6] (.mov .q (.reg .rsi) (.reg .r12)),
   encoding [0x4c, 0x89, 0xea] (.mov .q (.reg .rdx) (.reg .r13)),
   encoding [0xe8, 0xd9, 0xf3, 0xff, 0xff] (.call (.rel (-3111))),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x49, 0x8d, 0xb7, 0xd8, 0x08, 0x00, 0x00] (.lea .q .rsi (ea .r15 2264)),
   encoding [0x49, 0x8d, 0x97, 0xc0, 0x29, 0x00, 0x00] (.lea .q .rdx (ea .r15 10688)),
   encoding [0xe8, 0x23, 0xe9, 0xff, 0xff] (.call (.rel (-5853))),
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
  [0, 1, 2, 4, 6, 8, 10, 14, 17, 20, 23, 26, 30, 36, 40, 46, 50,
   52, 56, 60, 64, 67, 71, 77, 83, 87, 94, 98, 106, 114, 118, 126, 129, 133,
   137, 142, 149, 156, 159, 166, 171, 174, 180, 187, 194, 199, 202, 208, 219, 225, 228,
   235, 240, 247, 254, 257, 263, 267, 271, 274, 276, 279, 281, 285, 289, 296, 301, 306,
   309, 311, 318, 321, 328, 333, 338, 342, 349, 354, 359, 362, 364, 367, 370, 375, 378,
   380, 383, 388, 393, 396, 399, 402, 407, 410, 417, 424, 429, 433, 435, 437, 439, 441,
   442, 443]
abbrev Site := Fin 104
def sitePC (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 offsets[i.val]!
def instructionAt (i : Site) : Instr := instructions[i.val]!
def memoryImage (base : Address) (m : Mem) : List UInt8 :=
  (List.range Image.x86_64.length).map (fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i)))
def ImageLoaded (base : Address) (m : Mem) : Prop := memoryImage base m = Image.x86_64
def fetch (base : Address) (s : Cpu) : Option Instr :=
  let off := (s.rip - base).toNat
  if off ∈ offsets then decode ((memoryImage base s.mem).drop off) else none

end Discv5.NodesRecord.X86_64
