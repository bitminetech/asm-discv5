import X86.Semantics
import Models.Discv5OnFindNodeImage
import Proofs.Baseline

namespace Discv5.OnFindNode.X86_64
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
   encoding [0xbe, 0x01, 0x00, 0x00, 0x00] (.mov .d (.reg .rsi) (.imm 1)),
   encoding [0xe8, 0xf5, 0xf9, 0xff, 0xff] (.call (.rel (-1547))),
   encoding [0x48, 0x85, 0xc0] (.bin .test .q (.reg .rax) (.reg .rax)),
   encoding [0x0f, 0x84, 0x2d, 0x01, 0x00, 0x00] (.jcc .e (301)),
   encoding [0x48, 0x83, 0x38, 0x02] (.bin .cmp .q (.mem {base := some .rax, disp := 0}) (.imm 2)),
   encoding [0x0f, 0x85, 0x23, 0x01, 0x00, 0x00] (.jcc .ne (291)),
   encoding [0x4d, 0x8d, 0xb7, 0xe0, 0x5c, 0x00, 0x00] (.lea .q .r14 {base := some .r15, disp := 23776}),
   encoding [0x4d, 0x03, 0x76, 0x08] (.bin .add .q (.reg .r14) (.mem {base := some .r14, disp := 8})),
   encoding [0x48, 0x89, 0xc3] (.mov .q (.reg .rbx) (.reg .rax)),
   encoding [0x4c, 0x29, 0xf3] (.bin .sub .q (.reg .rbx) (.reg .r14)),
   encoding [0x48, 0xc1, 0xeb, 0x05] (.shift .shr .q (.reg .rbx) (.imm8 5)),
   encoding [0x48, 0x8b, 0x68, 0x18] (.mov .q (.reg .rbp) (.mem {base := some .rax, disp := 24})),
   encoding [0x48, 0x01, 0xdd] (.bin .add .q (.reg .rbp) (.reg .rbx)),
   encoding [0x48, 0xff, 0xc3] (.un .inc .q (.reg .rbx)),
   encoding [0x45, 0x31, 0xe4] (.bin .xor .d (.reg .r12) (.reg .r12)),
   encoding [0x48, 0x39, 0xeb] (.bin .cmp .q (.reg .rbx) (.reg .rbp)),
   encoding [0x73, 0x50] (.jcc .ae (80)),
   encoding [0x48, 0x89, 0xde] (.mov .q (.reg .rsi) (.reg .rbx)),
   encoding [0x48, 0xc1, 0xe6, 0x05] (.shift .shl .q (.reg .rsi) (.imm8 5)),
   encoding [0x4c, 0x01, 0xf6] (.bin .add .q (.reg .rsi) (.reg .r14)),
   encoding [0x48, 0x03, 0x5e, 0x18] (.bin .add .q (.reg .rbx) (.mem {base := some .rsi, disp := 24})),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0xe8, 0xe5, 0xf9, 0xff, 0xff] (.call (.rel (-1563))),
   encoding [0x48, 0x85, 0xd2] (.bin .test .q (.reg .rdx) (.reg .rdx)),
   encoding [0x0f, 0x84, 0xdd, 0x00, 0x00, 0x00] (.jcc .e (221)),
   encoding [0x48, 0x3d, 0x00, 0x01, 0x00, 0x00] (.bin .cmp .q (.reg .rax) (.imm 256)),
   encoding [0x77, 0xd4] (.jcc .a (-44)),
   encoding [0x49, 0x83, 0xfc, 0x10] (.bin .cmp .q (.reg .r12) (.imm 16)),
   encoding [0x73, 0xce] (.jcc .ae (-50)),
   encoding [0x31, 0xc9] (.bin .xor .d (.reg .rcx) (.reg .rcx)),
   encoding [0x4c, 0x39, 0xe1] (.bin .cmp .q (.reg .rcx) (.reg .r12)),
   encoding [0x73, 0x0f] (.jcc .ae (15)),
   encoding [0x49, 0x3b, 0x84, 0xcf, 0xe0, 0x33, 0x00, 0x00] (.bin .cmp .q (.reg .rax) (.mem {base := some .r15, index := some .rcx, scale := .s8, disp := 13280})),
   encoding [0x74, 0xbd] (.jcc .e (-67)),
   encoding [0x48, 0xff, 0xc1] (.un .inc .q (.reg .rcx)),
   encoding [0xeb, 0xec] (.jmp (.rel (-20))),
   encoding [0x4b, 0x89, 0x84, 0xe7, 0xe0, 0x33, 0x00, 0x00] (.mov .q (.mem {base := some .r15, index := some .r12, scale := .s8, disp := 13280}) (.reg .rax)),
   encoding [0x49, 0xff, 0xc4] (.un .inc .q (.reg .r12)),
   encoding [0xeb, 0xab] (.jmp (.rel (-85))),
   encoding [0x45, 0x31, 0xed] (.bin .xor .d (.reg .r13) (.reg .r13)),
   encoding [0x45, 0x31, 0xf6] (.bin .xor .d (.reg .r14) (.reg .r14)),
   encoding [0x4d, 0x39, 0xe6] (.bin .cmp .q (.reg .r14) (.reg .r12)),
   encoding [0x73, 0x7f] (.jcc .ae (127)),
   encoding [0x49, 0x83, 0xfd, 0x10] (.bin .cmp .q (.reg .r13) (.imm 16)),
   encoding [0x73, 0x79] (.jcc .ae (121)),
   encoding [0x4b, 0x8b, 0x84, 0xf7, 0xe0, 0x33, 0x00, 0x00] (.mov .q (.reg .rax) (.mem {base := some .r15, index := some .r14, scale := .s8, disp := 13280})),
   encoding [0x48, 0x89, 0x04, 0x24] (.mov .q (.mem {base := some .rsp, disp := 0}) (.reg .rax)),
   encoding [0x49, 0xff, 0xc6] (.un .inc .q (.reg .r14)),
   encoding [0x48, 0x85, 0xc0] (.bin .test .q (.reg .rax) (.reg .rax)),
   encoding [0x75, 0x11] (.jcc .ne (17)),
   encoding [0x4b, 0xc7, 0x84, 0xef, 0x60, 0x34, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (.mov .q (.mem {base := some .r15, index := some .r13, scale := .s8, disp := 13408}) (.imm 0)),
   encoding [0x49, 0xff, 0xc5] (.un .inc .q (.reg .r13)),
   encoding [0xeb, 0xd0] (.jmp (.rel (-48))),
   encoding [0x49, 0x8b, 0x5f, 0x08] (.mov .q (.reg .rbx) (.mem {base := some .r15, disp := 8})),
   encoding [0x48, 0x81, 0xc3, 0x30, 0x08, 0x00, 0x00] (.bin .add .q (.reg .rbx) (.imm 2096)),
   encoding [0xbd, 0xba, 0x01, 0x00, 0x00] (.mov .d (.reg .rbp) (.imm 442)),
   encoding [0x49, 0x83, 0xfd, 0x10] (.bin .cmp .q (.reg .r13) (.imm 16)),
   encoding [0x73, 0xba] (.jcc .ae (-70)),
   encoding [0x80, 0x7b, 0x68, 0x01] (.bin .cmp .b (.mem {base := some .rbx, disp := 104}) (.imm 1)),
   encoding [0x75, 0x27] (.jcc .ne (39)),
   encoding [0x80, 0x7b, 0x6a, 0x00] (.bin .cmp .b (.mem {base := some .rbx, disp := 106}) (.imm 0)),
   encoding [0x74, 0x21] (.jcc .e (33)),
   encoding [0x49, 0x8b, 0x7f, 0x08] (.mov .q (.reg .rdi) (.mem {base := some .r15, disp := 8})),
   encoding [0x48, 0x83, 0xc7, 0x48] (.bin .add .q (.reg .rdi) (.imm 72)),
   encoding [0x48, 0x89, 0xde] (.mov .q (.reg .rsi) (.reg .rbx)),
   encoding [0xe8, 0x13, 0xca, 0xff, 0xff] (.call (.rel (-13805))),
   encoding [0x48, 0x3b, 0x04, 0x24] (.bin .cmp .q (.reg .rax) (.mem {base := some .rsp, disp := 0})),
   encoding [0x75, 0x0b] (.jcc .ne (11)),
   encoding [0x4b, 0x89, 0x9c, 0xef, 0x60, 0x34, 0x00, 0x00] (.mov .q (.mem {base := some .r15, index := some .r13, scale := .s8, disp := 13408}) (.reg .rbx)),
   encoding [0x49, 0xff, 0xc5] (.un .inc .q (.reg .r13)),
   encoding [0x48, 0x81, 0xc3, 0xc0, 0x01, 0x00, 0x00] (.bin .add .q (.reg .rbx) (.imm 448)),
   encoding [0x48, 0xff, 0xcd] (.un .dec .q (.reg .rbp)),
   encoding [0x75, 0xc1] (.jcc .ne (-63)),
   encoding [0xe9, 0x7c, 0xff, 0xff, 0xff] (.jmp (.rel (-132))),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x4c, 0x89, 0xee] (.mov .q (.reg .rsi) (.reg .r13)),
   encoding [0x31, 0xd2] (.bin .xor .d (.reg .rdx) (.reg .rdx)),
   encoding [0x31, 0xc9] (.bin .xor .d (.reg .rcx) (.reg .rcx)),
   encoding [0xe8, 0x32, 0xfe, 0xff, 0xff] (.call (.rel (-462))),
   encoding [0x48, 0x89, 0xc1] (.mov .q (.reg .rcx) (.reg .rax)),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x4c, 0x89, 0xee] (.mov .q (.reg .rsi) (.reg .r13)),
   encoding [0xba, 0x01, 0x00, 0x00, 0x00] (.mov .d (.reg .rdx) (.imm 1)),
   encoding [0xe8, 0x1f, 0xfe, 0xff, 0xff] (.call (.rel (-481))),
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
  [0, 1, 2, 4, 6, 8, 10, 14, 17, 22, 27, 30, 36, 40, 46, 53, 57, 60, 63, 67, 71, 74, 77, 80, 83, 85, 88, 92, 95, 99, 102, 107, 110, 116, 122, 124, 128, 130, 132, 135, 137, 145, 147, 150, 152, 160, 163, 165, 168, 171, 174, 176, 180, 182, 190, 194, 197, 200, 202, 214, 217, 219, 223, 230, 235, 239, 241, 245, 247, 251, 253, 257, 261, 264, 269, 273, 275, 283, 286, 293, 296, 298, 303, 306, 309, 311, 313, 318, 321, 324, 327, 332, 337, 341, 343, 345, 347, 349, 350, 351]
abbrev Site := Fin 100
def sitePC (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 offsets[i.val]!
def instructionAt (i : Site) : Instr := instructions[i.val]!
def memoryImage (base : Address) (m : Mem) : List UInt8 :=
  (List.range Image.x86_64.length).map (fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i)))
def ImageLoaded (base : Address) (m : Mem) : Prop := memoryImage base m = Image.x86_64
def fetch (base : Address) (s : Cpu) : Option Instr :=
  let off := (s.rip - base).toNat
  if off ∈ offsets then decode ((memoryImage base s.mem).drop off) else none

end Discv5.OnFindNode.X86_64
