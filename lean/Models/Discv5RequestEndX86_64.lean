import X86.Semantics
import Models.Discv5RequestEndImage
import Proofs.Baseline

namespace Discv5.RequestEnd.X86_64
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
   encoding [0xc6, 0x43, 0x7c, 0x00] (.mov .b (.mem {base := some .rbx, disp := 124}) (.imm 0)),
   encoding [0x44, 0x0f, 0xb6, 0x63, 0x7e] (.movx .zero .d .b .r12 (.mem {base := some .rbx, disp := 126})),
   encoding [0x41, 0x83, 0xfc, 0x02] (.bin .cmp .d (.reg .r12) (.imm 2)),
   encoding [0x75, 0x5f] (.jcc .ne (95)),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x48, 0x89, 0xde] (.mov .q (.reg .rsi) (.reg .rbx)),
   encoding [0xe8, 0x8f, 0xf3, 0xff, 0xff] (.call (.rel (-3185))),
   encoding [0x48, 0x85, 0xc0] (.bin .test .q (.reg .rax) (.reg .rax)),
   encoding [0x0f, 0x84, 0x9f, 0x00, 0x00, 0x00] (.jcc .e (159)),
   encoding [0x49, 0x89, 0xc5] (.mov .q (.reg .r13) (.reg .rax)),
   encoding [0x41, 0xc6, 0x45, 0x6c, 0x00] (.mov .b (.mem {base := some .r13, disp := 108}) (.imm 0)),
   encoding [0x48, 0x85, 0xed] (.bin .test .q (.reg .rbp) (.reg .rbp)),
   encoding [0x74, 0x0f] (.jcc .e (15)),
   encoding [0x41, 0xc6, 0x45, 0x6a, 0x01] (.mov .b (.mem {base := some .r13, disp := 106}) (.imm 1)),
   encoding [0x41, 0xc6, 0x45, 0x6b, 0x00] (.mov .b (.mem {base := some .r13, disp := 107}) (.imm 0)),
   encoding [0xe9, 0x83, 0x00, 0x00, 0x00] (.jmp (.rel (131))),
   encoding [0x41, 0x0f, 0xb6, 0x45, 0x6b] (.movx .zero .d .b .rax (.mem {base := some .r13, disp := 107})),
   encoding [0xff, 0xc0] (.un .inc .d (.reg .rax)),
   encoding [0x41, 0x88, 0x45, 0x6b] (.mov .b (.mem {base := some .r13, disp := 107}) (.reg .rax)),
   encoding [0x49, 0x8b, 0x4f, 0x18] (.mov .q (.reg .rcx) (.mem {base := some .r15, disp := 24})),
   encoding [0x49, 0x89, 0x8d, 0x80, 0x00, 0x00, 0x00] (.mov .q (.mem {base := some .r13, disp := 128}) (.reg .rcx)),
   encoding [0x41, 0x80, 0x7d, 0x6a, 0x00] (.bin .cmp .b (.mem {base := some .r13, disp := 106}) (.imm 0)),
   encoding [0x74, 0x05] (.jcc .e (5)),
   encoding [0x83, 0xf8, 0x03] (.bin .cmp .d (.reg .rax) (.imm 3)),
   encoding [0x72, 0x61] (.jcc .b (97)),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x4c, 0x89, 0xee] (.mov .q (.reg .rsi) (.reg .r13)),
   encoding [0xe8, 0x3d, 0xf8, 0xff, 0xff] (.call (.rel (-1987))),
   encoding [0xeb, 0x54] (.jmp (.rel (84))),
   encoding [0x41, 0x83, 0xfc, 0x01] (.bin .cmp .d (.reg .r12) (.imm 1)),
   encoding [0x75, 0x4e] (.jcc .ne (78)),
   encoding [0x0f, 0xb6, 0x43, 0x7f] (.movx .zero .d .b .rax (.mem {base := some .rbx, disp := 127})),
   encoding [0x48, 0x69, 0xc0, 0x38, 0x07, 0x00, 0x00] (.imulr .q .rax (.reg .rax) (some 1848)),
   encoding [0x4d, 0x8b, 0x6f, 0x08] (.mov .q (.reg .r13) (.mem {base := some .r15, disp := 8})),
   encoding [0x4d, 0x8d, 0xac, 0x05, 0xb0, 0xa1, 0x03, 0x00] (.lea .q .r13 {base := some .r13, index := some .rax, scale := .s1, disp := 238000}),
   encoding [0x49, 0x83, 0x7d, 0x20, 0x00] (.bin .cmp .q (.mem {base := some .r13, disp := 32}) (.imm 0)),
   encoding [0x74, 0x30] (.jcc .e (48)),
   encoding [0x4c, 0x89, 0xef] (.mov .q (.reg .rdi) (.reg .r13)),
   encoding [0x48, 0x89, 0xde] (.mov .q (.reg .rsi) (.reg .rbx)),
   encoding [0xe8, 0x3c, 0x00, 0x00, 0x00] (.call (.rel (60))),
   encoding [0x48, 0x85, 0xc0] (.bin .test .q (.reg .rax) (.reg .rax)),
   encoding [0x74, 0x15] (.jcc .e (21)),
   encoding [0xb9, 0x03, 0x00, 0x00, 0x00] (.mov .d (.reg .rcx) (.imm 3)),
   encoding [0xba, 0x02, 0x00, 0x00, 0x00] (.mov .d (.reg .rdx) (.imm 2)),
   encoding [0x48, 0x85, 0xed] (.bin .test .q (.reg .rbp) (.reg .rbp)),
   encoding [0x48, 0x0f, 0x45, 0xca] (.cmov .ne .q .rcx (.reg .rdx)),
   encoding [0x48, 0x89, 0x48, 0x68] (.mov .q (.mem {base := some .rax, disp := 104}) (.reg .rcx)),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x4c, 0x89, 0xee] (.mov .q (.reg .rsi) (.reg .r13)),
   encoding [0xe8, 0x37, 0x02, 0x00, 0x00] (.call (.rel (567))),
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
  [0, 1, 2, 4, 6, 8, 10, 14, 17, 20, 23, 27, 32, 36, 38, 41, 44, 49, 52, 58, 61, 66, 69, 71, 76, 81, 86, 91, 93, 97, 101, 108, 113, 115, 118, 120, 123, 126, 131, 133, 137, 139, 143, 150, 154, 162, 167, 169, 172, 175, 180, 183, 185, 190, 195, 198, 202, 206, 209, 212, 217, 221, 223, 225, 227, 229, 230, 231]
abbrev Site := Fin 68
def sitePC (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 offsets[i.val]!
def instructionAt (i : Site) : Instr := instructions[i.val]!
def memoryImage (base : Address) (m : Mem) : List UInt8 :=
  (List.range Image.x86_64.length).map (fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i)))
def ImageLoaded (base : Address) (m : Mem) : Prop := memoryImage base m = Image.x86_64
def fetch (base : Address) (s : Cpu) : Option Instr :=
  let off := (s.rip - base).toNat
  if off ∈ offsets then decode ((memoryImage base s.mem).drop off) else none

end Discv5.RequestEnd.X86_64
