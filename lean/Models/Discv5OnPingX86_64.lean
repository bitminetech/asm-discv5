import X86.Semantics
import Models.Discv5OnPingImage
import Proofs.Baseline

namespace Discv5.OnPing.X86_64
open X86 Discv5.Baseline
private def ea (base : GPR) (disp : Address) : Ea := {base := some base, disp}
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
   encoding [0xbe, 0x01, 0x00, 0x00, 0x00] (.mov .d (.reg .rsi) (.imm 1)),
   encoding [0xe8, 0xa5, 0xfd, 0xff, 0xff] (.call (.rel (-603))),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x48, 0x89, 0xc6] (.mov .q (.reg .rsi) (.reg .rax)),
   encoding [0xe8, 0xda, 0xfd, 0xff, 0xff] (.call (.rel (-550))),
   encoding [0x48, 0x85, 0xd2] (.bin .test .q (.reg .rdx) (.reg .rdx)),
   encoding [0x74, 0x56] (.jcc .e 86),
   encoding [0x49, 0x8d, 0x5f, 0x20] (.lea .q .rbx (ea .r15 32)),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0xe8, 0x89, 0xff, 0xff, 0xff] (.call (.rel (-119))),
   encoding [0x48, 0x89, 0xc7] (.mov .q (.reg .rdi) (.reg .rax)),
   encoding [0x49, 0x8b, 0x47, 0x08] (.mov .q (.reg .rax) (.mem (ea .r15 8))),
   encoding [0x48, 0x8b, 0x70, 0x68] (.mov .q (.reg .rsi) (.mem (ea .rax 104))),
   encoding [0xe8, 0xc9, 0xcf, 0xff, 0xff] (.call (.rel (-12343))),
   encoding [0x48, 0x89, 0xc7] (.mov .q (.reg .rdi) (.reg .rax)),
   encoding [0x48, 0x8d, 0x73, 0x10] (.lea .q .rsi (ea .rbx 16)),
   encoding [0xba, 0x04, 0x00, 0x00, 0x00] (.mov .d (.reg .rdx) (.imm 4)),
   encoding [0xb9, 0x10, 0x00, 0x00, 0x00] (.mov .d (.reg .rcx) (.imm 16)),
   encoding [0x48, 0x83, 0x7b, 0x08, 0x04] (.bin .cmp .q (.mem (ea .rbx 8)) (.imm 4)),
   encoding [0x48, 0x0f, 0x45, 0xd1] (.cmov .ne .q .rdx (.reg .rcx)),
   encoding [0xe8, 0x3a, 0xcf, 0xff, 0xff] (.call (.rel (-12486))),
   encoding [0x48, 0x89, 0xc7] (.mov .q (.reg .rdi) (.reg .rax)),
   encoding [0x48, 0x8b, 0x33] (.mov .q (.reg .rsi) (.mem (ea .rbx 0))),
   encoding [0xe8, 0x9f, 0xcf, 0xff, 0xff] (.call (.rel (-12385))),
   encoding [0x48, 0x89, 0xc2] (.mov .q (.reg .rdx) (.reg .rax)),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0xbe, 0x02, 0x00, 0x00, 0x00] (.mov .d (.reg .rsi) (.imm 2)),
   encoding [0xe8, 0xff, 0xfe, 0xff, 0xff] (.call (.rel (-257))),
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
  [0, 1, 2, 4, 6, 8, 10, 14, 17, 22, 27, 30, 33, 38, 41, 43, 47, 50, 55, 58, 62, 66, 71, 74, 78, 83, 88, 93, 97, 102, 105, 108, 113, 116, 119, 124, 129, 133, 135, 137, 139, 141, 142, 143]
abbrev Site := Fin 44
def sitePC (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 offsets[i.val]!
def instructionAt (i : Site) : Instr := instructions[i.val]!
def memoryImage (base : Address) (m : Mem) : List UInt8 :=
  (List.range Image.x86_64.length).map (fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i)))
def ImageLoaded (base : Address) (m : Mem) : Prop := memoryImage base m = Image.x86_64
def fetch (base : Address) (s : Cpu) : Option Instr :=
  let off := (s.rip - base).toNat
  if off ∈ offsets then decode ((memoryImage base s.mem).drop off) else none

end Discv5.OnPing.X86_64
