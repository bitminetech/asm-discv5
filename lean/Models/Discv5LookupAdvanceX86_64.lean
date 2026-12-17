import X86.Semantics
import Models.Discv5LookupAdvanceImage
import Proofs.Baseline

namespace Discv5.LookupAdvance.X86_64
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
   encoding [0x48, 0x89, 0xf3] (.mov .q (.reg .rbx) (.reg .rsi)),
   encoding [0x48, 0x83, 0x7b, 0x20, 0x00] (.bin .cmp .q (.mem {base := some .rbx, disp := 32}) (.imm 0)),
   encoding [0x0f, 0x84, 0xc8, 0x00, 0x00, 0x00] (.jcc .e (200)),
   encoding [0x49, 0x8b, 0x4f, 0x08] (.mov .q (.reg .rcx) (.mem {base := some .r15, disp := 8})),
   encoding [0x48, 0x81, 0xc1, 0xb0, 0xa1, 0x03, 0x00] (.bin .add .q (.reg .rcx) (.imm 238000)),
   encoding [0x48, 0x89, 0xd8] (.mov .q (.reg .rax) (.reg .rbx)),
   encoding [0x48, 0x29, 0xc8] (.bin .sub .q (.reg .rax) (.reg .rcx)),
   encoding [0x31, 0xd2] (.bin .xor .d (.reg .rdx) (.reg .rdx)),
   encoding [0xb9, 0x38, 0x07, 0x00, 0x00] (.mov .d (.reg .rcx) (.imm 1848)),
   encoding [0x48, 0xf7, 0xf1] (.muldiv .div .q (.reg .rcx)),
   encoding [0x48, 0x89, 0x04, 0x24] (.mov .q (.mem {base := some .rsp, disp := 0}) (.reg .rax)),
   encoding [0x31, 0xed] (.bin .xor .d (.reg .rbp) (.reg .rbp)),
   encoding [0x45, 0x31, 0xe4] (.bin .xor .d (.reg .r12) (.reg .r12)),
   encoding [0x4c, 0x3b, 0x63, 0x30] (.bin .cmp .q (.reg .r12) (.mem {base := some .rbx, disp := 48})),
   encoding [0x73, 0x18] (.jcc .ae (24)),
   encoding [0x4d, 0x6b, 0xec, 0x70] (.imulr .q .r13 (.reg .r12) (some 112)),
   encoding [0x4e, 0x8d, 0x6c, 0x2b, 0x38] (.lea .q .r13 {base := some .rbx, index := some .r13, scale := .s1, disp := 56}),
   encoding [0x49, 0x83, 0x7d, 0x68, 0x01] (.bin .cmp .q (.mem {base := some .r13, disp := 104}) (.imm 1)),
   encoding [0x75, 0x03] (.jcc .ne (3)),
   encoding [0x48, 0xff, 0xc5] (.un .inc .q (.reg .rbp)),
   encoding [0x49, 0xff, 0xc4] (.un .inc .q (.reg .r12)),
   encoding [0xeb, 0xe2] (.jmp (.rel (-30))),
   encoding [0x45, 0x31, 0xe4] (.bin .xor .d (.reg .r12) (.reg .r12)),
   encoding [0x45, 0x31, 0xf6] (.bin .xor .d (.reg .r14) (.reg .r14)),
   encoding [0x4c, 0x3b, 0x63, 0x30] (.bin .cmp .q (.reg .r12) (.mem {base := some .rbx, disp := 48})),
   encoding [0x73, 0x5b] (.jcc .ae (91)),
   encoding [0x4d, 0x6b, 0xec, 0x70] (.imulr .q .r13 (.reg .r12) (some 112)),
   encoding [0x4e, 0x8d, 0x6c, 0x2b, 0x38] (.lea .q .r13 {base := some .rbx, index := some .r13, scale := .s1, disp := 56}),
   encoding [0x49, 0x83, 0x7d, 0x68, 0x00] (.bin .cmp .q (.mem {base := some .r13, disp := 104}) (.imm 0)),
   encoding [0x75, 0x46] (.jcc .ne (70)),
   encoding [0x48, 0x83, 0xfd, 0x03] (.bin .cmp .q (.reg .rbp) (.imm 3)),
   encoding [0x73, 0x3d] (.jcc .ae (61)),
   encoding [0x48, 0x89, 0xdf] (.mov .q (.reg .rdi) (.reg .rbx)),
   encoding [0x4c, 0x89, 0xee] (.mov .q (.reg .rsi) (.reg .r13)),
   encoding [0xe8, 0xf2, 0xfe, 0xff, 0xff] (.call (.rel (-270))),
   encoding [0x48, 0x89, 0xd1] (.mov .q (.reg .rcx) (.reg .rdx)),
   encoding [0x49, 0x89, 0xc0] (.mov .q (.reg .r8) (.reg .rax)),
   encoding [0x48, 0x8b, 0x14, 0x24] (.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 0})),
   encoding [0x48, 0xc1, 0xe2, 0x10] (.shift .shl .q (.reg .rdx) (.imm8 16)),
   encoding [0x48, 0x81, 0xca, 0x03, 0x01, 0x00, 0x00] (.bin .or .q (.reg .rdx) (.imm 259)),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x4c, 0x89, 0xee] (.mov .q (.reg .rsi) (.reg .r13)),
   encoding [0xe8, 0x32, 0xfb, 0xff, 0xff] (.call (.rel (-1230))),
   encoding [0x48, 0x85, 0xc0] (.bin .test .q (.reg .rax) (.reg .rax)),
   encoding [0x74, 0x0d] (.jcc .e (13)),
   encoding [0x49, 0xc7, 0x45, 0x68, 0x01, 0x00, 0x00, 0x00] (.mov .q (.mem {base := some .r13, disp := 104}) (.imm 1)),
   encoding [0x48, 0xff, 0xc5] (.un .inc .q (.reg .rbp)),
   encoding [0xeb, 0x03] (.jmp (.rel (3))),
   encoding [0x49, 0xff, 0xc6] (.un .inc .q (.reg .r14)),
   encoding [0x49, 0xff, 0xc4] (.un .inc .q (.reg .r12)),
   encoding [0xeb, 0x9f] (.jmp (.rel (-97))),
   encoding [0x48, 0x89, 0xe8] (.mov .q (.reg .rax) (.reg .rbp)),
   encoding [0x4c, 0x09, 0xf0] (.bin .or .q (.reg .rax) (.reg .r14)),
   encoding [0x75, 0x17] (.jcc .ne (23)),
   encoding [0x48, 0xc7, 0x43, 0x20, 0x00, 0x00, 0x00, 0x00] (.mov .q (.mem {base := some .rbx, disp := 32}) (.imm 0)),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x48, 0x89, 0xde] (.mov .q (.reg .rsi) (.reg .rbx)),
   encoding [0x48, 0x8b, 0x53, 0x28] (.mov .q (.reg .rdx) (.mem {base := some .rbx, disp := 40})),
   encoding [0xe8, 0xe9, 0xf9, 0xff, 0xff] (.call (.rel (-1559))),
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
  [0, 1, 2, 4, 6, 8, 10, 14, 17, 20, 25, 31, 35, 42, 45, 48, 50, 55, 58, 62, 64, 67, 71, 73, 77, 82, 87, 89, 92, 95, 97, 100, 103, 107, 109, 113, 118, 123, 125, 129, 131, 134, 137, 142, 145, 148, 152, 156, 163, 166, 169, 174, 177, 179, 187, 190, 192, 195, 198, 200, 203, 206, 208, 216, 219, 222, 226, 231, 235, 237, 239, 241, 243, 244, 245]
abbrev Site := Fin 75
def sitePC (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 offsets[i.val]!
def instructionAt (i : Site) : Instr := instructions[i.val]!
def memoryImage (base : Address) (m : Mem) : List UInt8 :=
  (List.range Image.x86_64.length).map (fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i)))
def ImageLoaded (base : Address) (m : Mem) : Prop := memoryImage base m = Image.x86_64
def fetch (base : Address) (s : Cpu) : Option Instr :=
  let off := (s.rip - base).toNat
  if off ∈ offsets then decode ((memoryImage base s.mem).drop off) else none

end Discv5.LookupAdvance.X86_64
