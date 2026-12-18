import X86.Semantics
import Models.Discv5HandleMessageImage
import Proofs.Baseline

namespace Discv5.HandleMessage.X86_64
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
   encoding [0x49, 0x8d, 0x9f, 0x60, 0x15, 0x00, 0x00] (.lea .q .rbx {base := some .r15, disp := 5472}),
   encoding [0x48, 0x8b, 0x6b, 0x10] (.mov .q (.reg .rbp) (.mem {base := some .rbx, disp := 16})),
   encoding [0x48, 0x83, 0xfd, 0x02] (.bin .cmp .q (.reg .rbp) (.imm 2)),
   encoding [0x0f, 0x82, 0xf7, 0x00, 0x00, 0x00] (.jcc .b (247)),
   encoding [0x48, 0x03, 0x5b, 0x08] (.bin .add .q (.reg .rbx) (.mem {base := some .rbx, disp := 8})),
   encoding [0x44, 0x0f, 0xb6, 0x2b] (.movx .zero .d .b .r13 (.mem {base := some .rbx, disp := 0})),
   encoding [0x4d, 0x8d, 0xa7, 0xa8, 0x24, 0x00, 0x00] (.lea .q .r12 {base := some .r15, disp := 9384}),
   encoding [0x48, 0x8d, 0x45, 0xff] (.lea .q .rax {base := some .rbp, disp := (-1)}),
   encoding [0x49, 0x89, 0x44, 0x24, 0x10] (.mov .q (.mem {base := some .r12, disp := 16}) (.reg .rax)),
   encoding [0x49, 0xc7, 0x04, 0x24, 0x18, 0x05, 0x00, 0x00] (.mov .q (.mem {base := some .r12, disp := 0}) (.imm 1304)),
   encoding [0x49, 0xc7, 0x44, 0x24, 0x08, 0x18, 0x00, 0x00, 0x00] (.mov .q (.mem {base := some .r12, disp := 8}) (.imm 24)),
   encoding [0x49, 0x8d, 0x7c, 0x24, 0x18] (.lea .q .rdi {base := some .r12, disp := 24}),
   encoding [0x48, 0x8d, 0x73, 0x01] (.lea .q .rsi {base := some .rbx, disp := 1}),
   encoding [0x48, 0x8d, 0x55, 0xff] (.lea .q .rdx {base := some .rbp, disp := (-1)}),
   encoding [0xe8, 0xcf, 0xcf, 0xff, 0xff] (.call (.rel (-12337))),
   encoding [0x49, 0x8d, 0xb7, 0xe0, 0x5c, 0x00, 0x00] (.lea .q .rsi {base := some .r15, disp := 23776}),
   encoding [0x48, 0xc7, 0x06, 0x18, 0xa0, 0x00, 0x00] (.mov .q (.mem {base := some .rsi, disp := 0}) (.imm 40984)),
   encoding [0x4c, 0x89, 0xe7] (.mov .q (.reg .rdi) (.reg .r12)),
   encoding [0xe8, 0x00, 0x00, 0x00, 0x00] (.call (.rel (0))),
   encoding [0x48, 0x85, 0xc0] (.bin .test .q (.reg .rax) (.reg .rax)),
   encoding [0x0f, 0x85, 0x9d, 0x00, 0x00, 0x00] (.jcc .ne (157)),
   encoding [0x49, 0x8d, 0x87, 0xe0, 0x5c, 0x00, 0x00] (.lea .q .rax {base := some .r15, disp := 23776}),
   encoding [0x48, 0x03, 0x40, 0x08] (.bin .add .q (.reg .rax) (.mem {base := some .rax, disp := 8})),
   encoding [0x48, 0x83, 0x38, 0x02] (.bin .cmp .q (.mem {base := some .rax, disp := 0}) (.imm 2)),
   encoding [0x0f, 0x85, 0x88, 0x00, 0x00, 0x00] (.jcc .ne (136)),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x31, 0xf6] (.bin .xor .d (.reg .rsi) (.reg .rsi)),
   encoding [0xe8, 0xd1, 0xfe, 0xff, 0xff] (.call (.rel (-303))),
   encoding [0x48, 0x85, 0xc0] (.bin .test .q (.reg .rax) (.reg .rax)),
   encoding [0x74, 0x79] (.jcc .e (121)),
   encoding [0x49, 0x89, 0xc6] (.mov .q (.reg .r14) (.reg .rax)),
   encoding [0x49, 0x83, 0x3e, 0x01] (.bin .cmp .q (.mem {base := some .r14, disp := 0}) (.imm 1)),
   encoding [0x75, 0x70] (.jcc .ne (112)),
   encoding [0x49, 0x8b, 0x6e, 0x10] (.mov .q (.reg .rbp) (.mem {base := some .r14, disp := 16})),
   encoding [0x48, 0x83, 0xfd, 0x08] (.bin .cmp .q (.reg .rbp) (.imm 8)),
   encoding [0x77, 0x66] (.jcc .a (102)),
   encoding [0x49, 0x89, 0x6f, 0x48] (.mov .q (.mem {base := some .r15, disp := 72}) (.reg .rbp)),
   encoding [0x49, 0xc7, 0x47, 0x40, 0x00, 0x00, 0x00, 0x00] (.mov .q (.mem {base := some .r15, disp := 64}) (.imm 0)),
   encoding [0x49, 0x8d, 0x7f, 0x40] (.lea .q .rdi {base := some .r15, disp := 64}),
   encoding [0x49, 0x8b, 0x76, 0x08] (.mov .q (.reg .rsi) (.mem {base := some .r14, disp := 8})),
   encoding [0x49, 0x8d, 0xb4, 0x37, 0xc0, 0x24, 0x00, 0x00] (.lea .q .rsi {base := some .r15, index := some .rsi, scale := .s1, disp := 9408}),
   encoding [0x48, 0x89, 0xea] (.mov .q (.reg .rdx) (.reg .rbp)),
   encoding [0xe8, 0x55, 0xcf, 0xff, 0xff] (.call (.rel (-12459))),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x41, 0x83, 0xfd, 0x01] (.bin .cmp .d (.reg .r13) (.imm 1)),
   encoding [0x75, 0x07] (.jcc .ne (7)),
   encoding [0xe8, 0xc7, 0x00, 0x00, 0x00] (.call (.rel (199))),
   encoding [0xeb, 0x32] (.jmp (.rel (50))),
   encoding [0x41, 0x83, 0xfd, 0x02] (.bin .cmp .d (.reg .r13) (.imm 2)),
   encoding [0x75, 0x07] (.jcc .ne (7)),
   encoding [0xe8, 0x8a, 0x01, 0x00, 0x00] (.call (.rel (394))),
   encoding [0xeb, 0x25] (.jmp (.rel (37))),
   encoding [0x41, 0x83, 0xfd, 0x03] (.bin .cmp .d (.reg .r13) (.imm 3)),
   encoding [0x75, 0x07] (.jcc .ne (7)),
   encoding [0xe8, 0x5d, 0x04, 0x00, 0x00] (.call (.rel (1117))),
   encoding [0xeb, 0x18] (.jmp (.rel (24))),
   encoding [0x41, 0x83, 0xfd, 0x04] (.bin .cmp .d (.reg .r13) (.imm 4)),
   encoding [0x75, 0x07] (.jcc .ne (7)),
   encoding [0xe8, 0x70, 0x07, 0x00, 0x00] (.call (.rel (1904))),
   encoding [0xeb, 0x0b] (.jmp (.rel (11))),
   encoding [0x41, 0x83, 0xfd, 0x05] (.bin .cmp .d (.reg .r13) (.imm 5)),
   encoding [0x75, 0x05] (.jcc .ne (5)),
   encoding [0xe8, 0x23, 0x01, 0x00, 0x00] (.call (.rel (291))),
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
  [0, 1, 2, 4, 6, 8, 10, 14, 17, 24, 28, 32, 38, 42, 46, 53, 57, 62, 70, 79, 84, 88, 92, 97, 104, 111, 114, 119, 122, 128, 135, 139, 143, 149, 152, 154, 159, 162, 164, 167, 171, 173, 177, 181, 183, 187, 195, 199, 203, 211, 214, 219, 222, 226, 228, 233, 235, 239, 241, 246, 248, 252, 254, 259, 261, 265, 267, 272, 274, 278, 280, 285, 289, 291, 293, 295, 297, 298, 299]
abbrev Site := Fin 79
def sitePC (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 offsets[i.val]!
def instructionAt (i : Site) : Instr := instructions[i.val]!
def memoryImage (base : Address) (m : Mem) : List UInt8 :=
  (List.range Image.x86_64.length).map (fun i =>
    if 115 ≤ i ∧ i < 119 then 0 else UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i)))
def ImageLoaded (base : Address) (m : Mem) : Prop := memoryImage base m = Image.x86_64
def fetch (base : Address) (s : Cpu) : Option Instr :=
  let off := (s.rip - base).toNat
  if off = 114 then
    if s.mem.read s.rip = 0xe8#8 then
      some ⟨.call (.rel ((s.mem.readSize .d (s.rip + 1)).truncate 32 |>.signExtend 64)),5⟩
    else none
  else if off ∈ offsets then decode ((memoryImage base s.mem).drop off) else none

end Discv5.HandleMessage.X86_64
