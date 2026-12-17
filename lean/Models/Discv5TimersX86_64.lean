import X86.Semantics
import Models.Discv5TimersImage
import Proofs.Baseline

namespace Discv5.Timers.X86_64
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
   encoding [0x49, 0x8b, 0x5f, 0x08] (.mov .q (.reg .rbx) (.mem {base := some .r15, disp := 8})),
   encoding [0x4d, 0x8b, 0x6f, 0x18] (.mov .q (.reg .r13) (.mem {base := some .r15, disp := 24})),
   encoding [0x48, 0x8d, 0xab, 0xb0, 0x8e, 0x03, 0x00] (.lea .q .rbp {base := some .rbx, disp := 233136}),
   encoding [0x41, 0xbc, 0x20, 0x00, 0x00, 0x00] (.mov .d (.reg .r12) (.imm 32)),
   encoding [0x80, 0x7d, 0x7c, 0x00] (.bin .cmp .b (.mem {base := some .rbp, disp := 124}) (.imm 0)),
   encoding [0x74, 0x20] (.jcc .e (32)),
   encoding [0x4c, 0x3b, 0xad, 0x80, 0x00, 0x00, 0x00] (.bin .cmp .q (.reg .r13) (.mem {base := some .rbp, disp := 128})),
   encoding [0x72, 0x17] (.jcc .b (23)),
   encoding [0x31, 0xd2] (.bin .xor .d (.reg .rdx) (.reg .rdx)),
   encoding [0x80, 0xbd, 0x89, 0x00, 0x00, 0x00, 0x00] (.bin .cmp .b (.mem {base := some .rbp, disp := 137}) (.imm 0)),
   encoding [0x0f, 0x95, 0xc2] (.setcc .ne (.reg .rdx)),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x48, 0x89, 0xee] (.mov .q (.reg .rsi) (.reg .rbp)),
   encoding [0xe8, 0xf4, 0xe7, 0xff, 0xff] (.call (.rel (-6156))),
   encoding [0x48, 0x81, 0xc5, 0x98, 0x00, 0x00, 0x00] (.bin .add .q (.reg .rbp) (.imm 152)),
   encoding [0x49, 0xff, 0xcc] (.un .dec .q (.reg .r12)),
   encoding [0x75, 0xce] (.jcc .ne (-50)),
   encoding [0x4c, 0x3b, 0xab, 0xa0, 0x00, 0x00, 0x00] (.bin .cmp .q (.reg .r13) (.mem {base := some .rbx, disp := 160})),
   encoding [0x0f, 0x82, 0x85, 0x00, 0x00, 0x00] (.jcc .b (133)),
   encoding [0x49, 0x8d, 0x85, 0xe8, 0x03, 0x00, 0x00] (.lea .q .rax {base := some .r13, disp := 1000}),
   encoding [0x48, 0x89, 0x83, 0xa0, 0x00, 0x00, 0x00] (.mov .q (.mem {base := some .rbx, disp := 160}) (.reg .rax)),
   encoding [0x48, 0x8d, 0xab, 0x30, 0x08, 0x00, 0x00] (.lea .q .rbp {base := some .rbx, disp := 2096}),
   encoding [0x41, 0xbc, 0xba, 0x01, 0x00, 0x00] (.mov .d (.reg .r12) (.imm 442)),
   encoding [0x45, 0x31, 0xf6] (.bin .xor .d (.reg .r14) (.reg .r14)),
   encoding [0x80, 0x7d, 0x68, 0x01] (.bin .cmp .b (.mem {base := some .rbp, disp := 104}) (.imm 1)),
   encoding [0x75, 0x23] (.jcc .ne (35)),
   encoding [0x80, 0x7d, 0x6c, 0x00] (.bin .cmp .b (.mem {base := some .rbp, disp := 108}) (.imm 0)),
   encoding [0x75, 0x1d] (.jcc .ne (29)),
   encoding [0x48, 0x8b, 0x85, 0x80, 0x00, 0x00, 0x00] (.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 128})),
   encoding [0x4c, 0x39, 0xe8] (.bin .cmp .q (.reg .rax) (.reg .r13)),
   encoding [0x77, 0x11] (.jcc .a (17)),
   encoding [0x4d, 0x85, 0xf6] (.bin .test .q (.reg .r14) (.reg .r14)),
   encoding [0x74, 0x09] (.jcc .e (9)),
   encoding [0x49, 0x3b, 0x86, 0x80, 0x00, 0x00, 0x00] (.bin .cmp .q (.reg .rax) (.mem {base := some .r14, disp := 128})),
   encoding [0x73, 0x03] (.jcc .ae (3)),
   encoding [0x49, 0x89, 0xee] (.mov .q (.reg .r14) (.reg .rbp)),
   encoding [0x48, 0x81, 0xc5, 0xc0, 0x01, 0x00, 0x00] (.bin .add .q (.reg .rbp) (.imm 448)),
   encoding [0x49, 0xff, 0xcc] (.un .dec .q (.reg .r12)),
   encoding [0x75, 0xcb] (.jcc .ne (-53)),
   encoding [0x4d, 0x85, 0xf6] (.bin .test .q (.reg .r14) (.reg .r14)),
   encoding [0x74, 0x2d] (.jcc .e (45)),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x4c, 0x89, 0xf6] (.mov .q (.reg .rsi) (.reg .r14)),
   encoding [0xba, 0x01, 0x02, 0x00, 0x00] (.mov .d (.reg .rdx) (.imm 513)),
   encoding [0x31, 0xc9] (.bin .xor .d (.reg .rcx) (.reg .rcx)),
   encoding [0x45, 0x31, 0xc0] (.bin .xor .d (.reg .r8) (.reg .r8)),
   encoding [0xe8, 0x5e, 0xe6, 0xff, 0xff] (.call (.rel (-6562))),
   encoding [0x48, 0x85, 0xc0] (.bin .test .q (.reg .rax) (.reg .rax)),
   encoding [0x74, 0x13] (.jcc .e (19)),
   encoding [0x41, 0xc6, 0x46, 0x6c, 0x01] (.mov .b (.mem {base := some .r14, disp := 108}) (.imm 1)),
   encoding [0x49, 0x8d, 0x85, 0x30, 0x75, 0x00, 0x00] (.lea .q .rax {base := some .r13, disp := 30000}),
   encoding [0x49, 0x89, 0x86, 0x80, 0x00, 0x00, 0x00] (.mov .q (.mem {base := some .r14, disp := 128}) (.reg .rax)),
   encoding [0x48, 0x8b, 0x83, 0xa8, 0x00, 0x00, 0x00] (.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 168})),
   encoding [0x48, 0x85, 0xc0] (.bin .test .q (.reg .rax) (.reg .rax)),
   encoding [0x74, 0x20] (.jcc .e (32)),
   encoding [0x49, 0x39, 0xc5] (.bin .cmp .q (.reg .r13) (.reg .rax)),
   encoding [0x72, 0x1b] (.jcc .b (27)),
   encoding [0xb8, 0x40, 0x77, 0x1b, 0x00] (.mov .d (.reg .rax) (.imm 1800000)),
   encoding [0x4c, 0x01, 0xe8] (.bin .add .q (.reg .rax) (.reg .r13)),
   encoding [0x48, 0x89, 0x83, 0xa8, 0x00, 0x00, 0x00] (.mov .q (.mem {base := some .rbx, disp := 168}) (.reg .rax)),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x48, 0x8d, 0x73, 0x48] (.lea .q .rsi {base := some .rbx, disp := 72}),
   encoding [0xe8, 0x3a, 0xeb, 0xff, 0xff] (.call (.rel (-5318))),
   encoding [0x48, 0x8d, 0xab, 0xb0, 0xa1, 0x03, 0x00] (.lea .q .rbp {base := some .rbx, disp := 238000}),
   encoding [0x41, 0xbc, 0x04, 0x00, 0x00, 0x00] (.mov .d (.reg .r12) (.imm 4)),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x48, 0x89, 0xee] (.mov .q (.reg .rsi) (.reg .rbp)),
   encoding [0xe8, 0x22, 0xea, 0xff, 0xff] (.call (.rel (-5598))),
   encoding [0x48, 0x81, 0xc5, 0x38, 0x07, 0x00, 0x00] (.bin .add .q (.reg .rbp) (.imm 1848)),
   encoding [0x49, 0xff, 0xcc] (.un .dec .q (.reg .r12)),
   encoding [0x75, 0xe9] (.jcc .ne (-23)),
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
  [0, 1, 2, 4, 6, 8, 10, 14, 17, 21, 25, 32, 38, 42, 44, 51, 53, 55, 62, 65, 68, 71, 76, 83, 86, 88, 95, 101, 108, 115, 122, 128, 131, 135, 137, 141, 143, 150, 153, 155, 158, 160, 167, 169, 172, 179, 182, 184, 187, 189, 192, 195, 200, 202, 205, 210, 213, 215, 220, 227, 234, 241, 244, 246, 249, 251, 256, 259, 266, 269, 273, 278, 285, 291, 294, 297, 302, 309, 312, 314, 318, 320, 322, 324, 326, 327, 328]
abbrev Site := Fin 87
def sitePC (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 offsets[i.val]!
def instructionAt (i : Site) : Instr := instructions[i.val]!
def memoryImage (base : Address) (m : Mem) : List UInt8 :=
  (List.range Image.x86_64.length).map (fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i)))
def ImageLoaded (base : Address) (m : Mem) : Prop := memoryImage base m = Image.x86_64
def fetch (base : Address) (s : Cpu) : Option Instr :=
  let off := (s.rip - base).toNat
  if off ∈ offsets then decode ((memoryImage base s.mem).drop off) else none

end Discv5.Timers.X86_64
