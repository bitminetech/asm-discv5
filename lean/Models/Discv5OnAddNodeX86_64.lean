import X86.Semantics
import Models.Discv5OnAddNodeImage
import Proofs.Baseline

namespace Discv5.OnAddNode.X86_64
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
   encoding [0x48, 0x83, 0xec, 0x08] (.bin .sub .q (.reg .rsp) (.imm 8)),
   encoding [0x49, 0x89, 0xff] (.mov .q (.reg .r15) (.reg .rdi)),
   encoding [0x48, 0x89, 0xf3] (.mov .q (.reg .rbx) (.reg .rsi)),
   encoding [0x48, 0x8b, 0x6b, 0x10] (.mov .q (.reg .rbp) (mem .rbx 16)),
   encoding [0x48, 0x81, 0xfd, 0x2c, 0x01, 0x00, 0x00] (.bin .cmp .q (.reg .rbp) (.imm 300)),
   encoding [0x77, 0x62] (.jcc .a 98),
   encoding [0x4d, 0x8d, 0xa7, 0xc0, 0x29, 0x00, 0x00] (.lea .q .r12 (ea .r15 10688)),
   encoding [0x49, 0x89, 0x6c, 0x24, 0x10] (.mov .q (mem .r12 16) (.reg .rbp)),
   encoding [0x49, 0xc7, 0x04, 0x24, 0x48, 0x01, 0x00, 0x00] (.mov .q (mem .r12 0) (.imm 328)),
   encoding [0x49, 0xc7, 0x44, 0x24, 0x08, 0x18, 0x00, 0x00, 0x00] (.mov .q (mem .r12 8) (.imm 24)),
   encoding [0x49, 0x8d, 0x7c, 0x24, 0x18] (.lea .q .rdi (ea .r12 24)),
   encoding [0x48, 0x8d, 0x73, 0x18] (.lea .q .rsi (ea .rbx 24)),
   encoding [0x48, 0x89, 0xea] (.mov .q (.reg .rdx) (.reg .rbp)),
   encoding [0xe8, 0x61, 0xbf, 0xff, 0xff] (.call (.rel (-16543))),
   encoding [0x49, 0x8d, 0xb7, 0xe0, 0x34, 0x00, 0x00] (.lea .q .rsi (ea .r15 13536)),
   encoding [0x48, 0xc7, 0x06, 0x00, 0x28, 0x00, 0x00] (.mov .q (mem .rsi 0) (.imm 10240)),
   encoding [0x4c, 0x89, 0xe7] (.mov .q (.reg .rdi) (.reg .r12)),
   encoding [0x49, 0x8d, 0x97, 0xd8, 0x08, 0x00, 0x00] (.lea .q .rdx (ea .r15 2264)),
   encoding [0xe8, 0x04, 0xc3, 0xff, 0xff] (.call (.rel (-15612))),
   encoding [0x48, 0x85, 0xc0] (.bin .test .q (.reg .rax) (.reg .rax)),
   encoding [0x75, 0x12] (.jcc .ne 18),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x49, 0x8d, 0xb7, 0xd8, 0x08, 0x00, 0x00] (.lea .q .rsi (ea .r15 2264)),
   encoding [0x4c, 0x89, 0xe2] (.mov .q (.reg .rdx) (.reg .r12)),
   encoding [0xe8, 0x8d, 0xe0, 0xff, 0xff] (.call (.rel (-8051))),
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
  [0, 1, 2, 4, 6, 8, 10, 14, 17, 20, 24, 31, 33, 40, 45, 53, 62, 67, 71, 74, 79, 86, 93, 96, 103, 108, 111, 113, 116, 123, 126, 131, 135, 137, 139, 141, 143, 144, 145]
abbrev Site := Fin 39
def sitePC (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 offsets[i.val]!
def instructionAt (i : Site) : Instr := instructions[i.val]!
def memoryImage (base : Address) (m : Mem) : List UInt8 :=
  (List.range Image.x86_64.length).map (fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i)))
def ImageLoaded (base : Address) (m : Mem) : Prop := memoryImage base m = Image.x86_64
def fetch (base : Address) (s : Cpu) : Option Instr :=
  let off := (s.rip - base).toNat
  if off ∈ offsets then decode ((memoryImage base s.mem).drop off) else none

end Discv5.OnAddNode.X86_64
