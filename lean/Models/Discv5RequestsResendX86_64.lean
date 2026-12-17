import X86.Semantics
import Models.Discv5RequestsResendImage
import Proofs.Baseline

namespace Discv5.RequestsResend.X86_64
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
   encoding [0x49, 0x8b, 0x6f, 0x08] (.mov .q (.reg .rbp) (.mem {base := some .r15, disp := 8})),
   encoding [0x48, 0x81, 0xc5, 0xb0, 0x8e, 0x03, 0x00] (.bin .add .q (.reg .rbp) (.imm 233136)),
   encoding [0x41, 0xbc, 0x20, 0x00, 0x00, 0x00] (.mov .d (.reg .r12) (.imm 32)),
   encoding [0x48, 0x39, 0xdd] (.bin .cmp .q (.reg .rbp) (.reg .rbx)),
   encoding [0x74, 0x6e] (.jcc .e (110)),
   encoding [0x80, 0x7d, 0x7c, 0x01] (.bin .cmp .b (.mem {base := some .rbp, disp := 124}) (.imm 1)),
   encoding [0x75, 0x68] (.jcc .ne (104)),
   encoding [0x48, 0x89, 0xef] (.mov .q (.reg .rdi) (.reg .rbp)),
   encoding [0x48, 0x89, 0xde] (.mov .q (.reg .rsi) (.reg .rbx)),
   encoding [0xba, 0x20, 0x00, 0x00, 0x00] (.mov .d (.reg .rdx) (.imm 32)),
   encoding [0xe8, 0xf0, 0xc2, 0xff, 0xff] (.call (.rel (-15632))),
   encoding [0x48, 0x85, 0xc0] (.bin .test .q (.reg .rax) (.reg .rax)),
   encoding [0x74, 0x53] (.jcc .e (83)),
   encoding [0x48, 0x8d, 0x7d, 0x48] (.lea .q .rdi {base := some .rbp, disp := 72}),
   encoding [0x48, 0x8d, 0x73, 0x48] (.lea .q .rsi {base := some .rbx, disp := 72}),
   encoding [0xba, 0x20, 0x00, 0x00, 0x00] (.mov .d (.reg .rdx) (.imm 32)),
   encoding [0xe8, 0xd9, 0xc2, 0xff, 0xff] (.call (.rel (-15655))),
   encoding [0x48, 0x85, 0xc0] (.bin .test .q (.reg .rax) (.reg .rax)),
   encoding [0x74, 0x3c] (.jcc .e (60)),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x48, 0x89, 0xee] (.mov .q (.reg .rsi) (.reg .rbp)),
   encoding [0xe8, 0x49, 0xeb, 0xff, 0xff] (.call (.rel (-5303))),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x48, 0x89, 0xee] (.mov .q (.reg .rsi) (.reg .rbp)),
   encoding [0x48, 0x8d, 0x55, 0x48] (.lea .q .rdx {base := some .rbp, disp := 72}),
   encoding [0xe8, 0xda, 0xe6, 0xff, 0xff] (.call (.rel (-6438))),
   encoding [0x48, 0x8d, 0x7d, 0x70] (.lea .q .rdi {base := some .rbp, disp := 112}),
   encoding [0x48, 0x89, 0xc6] (.mov .q (.reg .rsi) (.reg .rax)),
   encoding [0xba, 0x0c, 0x00, 0x00, 0x00] (.mov .d (.reg .rdx) (.imm 12)),
   encoding [0xe8, 0x89, 0xc2, 0xff, 0xff] (.call (.rel (-15735))),
   encoding [0x49, 0x8b, 0x47, 0x18] (.mov .q (.reg .rax) (.mem {base := some .r15, disp := 24})),
   encoding [0x48, 0x05, 0xe8, 0x03, 0x00, 0x00] (.bin .add .q (.reg .rax) (.imm 1000)),
   encoding [0x48, 0x89, 0x85, 0x80, 0x00, 0x00, 0x00] (.mov .q (.mem {base := some .rbp, disp := 128}) (.reg .rax)),
   encoding [0x48, 0x81, 0xc5, 0x98, 0x00, 0x00, 0x00] (.bin .add .q (.reg .rbp) (.imm 152)),
   encoding [0x49, 0xff, 0xcc] (.un .dec .q (.reg .r12)),
   encoding [0x75, 0x81] (.jcc .ne (-127)),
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
  [0, 1, 2, 4, 6, 8, 10, 14, 17, 20, 24, 31, 37, 40, 42, 46, 48, 51, 54, 59, 64, 67, 69, 73, 77, 82, 87, 90, 92, 95, 98, 103, 106, 109, 113, 118, 122, 125, 130, 135, 139, 145, 152, 159, 162, 164, 168, 170, 172, 174, 176, 177, 178]
abbrev Site := Fin 53
def sitePC (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 offsets[i.val]!
def instructionAt (i : Site) : Instr := instructions[i.val]!
def memoryImage (base : Address) (m : Mem) : List UInt8 :=
  (List.range Image.x86_64.length).map (fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i)))
def ImageLoaded (base : Address) (m : Mem) : Prop := memoryImage base m = Image.x86_64
def fetch (base : Address) (s : Cpu) : Option Instr :=
  let off := (s.rip - base).toNat
  if off ∈ offsets then decode ((memoryImage base s.mem).drop off) else none

end Discv5.RequestsResend.X86_64
