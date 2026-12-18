import X86.Semantics
import Models.Discv5OnMessagePacketImage
import Proofs.Baseline

namespace Discv5.OnMessagePacket.X86_64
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
   encoding [0x49, 0x8d, 0x9f, 0xb0, 0x00, 0x00, 0x00] (.lea .q .rbx {base := some .r15, disp := 176}),
   encoding [0x49, 0x8d, 0x6f, 0x20] (.lea .q .rbp {base := some .r15, disp := 32}),
   encoding [0x48, 0x89, 0xde] (.mov .q (.reg .rsi) (.reg .rbx)),
   encoding [0x48, 0x89, 0xea] (.mov .q (.reg .rdx) (.reg .rbp)),
   encoding [0xe8, 0xa9, 0xe0, 0xff, 0xff] (.call (.rel (-8023))),
   encoding [0x48, 0x85, 0xc0] (.bin .test .q (.reg .rax) (.reg .rax)),
   encoding [0x74, 0x3d] (.jcc .e (61)),
   encoding [0x49, 0x89, 0xc4] (.mov .q (.reg .r12) (.reg .rax)),
   encoding [0x49, 0x8d, 0xbf, 0x88, 0x00, 0x00, 0x00] (.lea .q .rdi {base := some .r15, disp := 136}),
   encoding [0x49, 0x8d, 0x74, 0x24, 0x58] (.lea .q .rsi {base := some .r12, disp := 88}),
   encoding [0x49, 0x8d, 0x97, 0x90, 0x1f, 0x00, 0x00] (.lea .q .rdx {base := some .r15, disp := 8080}),
   encoding [0x49, 0x8d, 0x8f, 0x60, 0x15, 0x00, 0x00] (.lea .q .rcx {base := some .r15, disp := 5472}),
   encoding [0xe8, 0x12, 0xd3, 0xff, 0xff] (.call (.rel (-11502))),
   encoding [0x48, 0x85, 0xc0] (.bin .test .q (.reg .rax) (.reg .rax)),
   encoding [0x75, 0x16] (.jcc .ne (22)),
   encoding [0x49, 0x8b, 0x47, 0x18] (.mov .q (.reg .rax) (.mem {base := some .r15, disp := 24})),
   encoding [0x48, 0xff, 0xc0] (.un .inc .q (.reg .rax)),
   encoding [0x49, 0x89, 0x44, 0x24, 0x40] (.mov .q (.mem {base := some .r12, disp := 64}) (.reg .rax)),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0xe8, 0x89, 0xf5, 0xff, 0xff] (.call (.rel (-2679))),
   encoding [0xeb, 0x44] (.jmp (.rel (68))),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x48, 0x89, 0xde] (.mov .q (.reg .rsi) (.reg .rbx)),
   encoding [0x48, 0x89, 0xea] (.mov .q (.reg .rdx) (.reg .rbp)),
   encoding [0x31, 0xc9] (.bin .xor .d (.reg .rcx) (.reg .rcx)),
   encoding [0xe8, 0xa7, 0xe1, 0xff, 0xff] (.call (.rel (-7769))),
   encoding [0x49, 0x89, 0xc4] (.mov .q (.reg .r12) (.reg .rax)),
   encoding [0x4d, 0x85, 0xe4] (.bin .test .q (.reg .r12) (.reg .r12)),
   encoding [0x75, 0x21] (.jcc .ne (33)),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x48, 0x89, 0xde] (.mov .q (.reg .rsi) (.reg .rbx)),
   encoding [0x48, 0x89, 0xea] (.mov .q (.reg .rdx) (.reg .rbp)),
   encoding [0xb9, 0x01, 0x00, 0x00, 0x00] (.mov .d (.reg .rcx) (.imm 1)),
   encoding [0xe8, 0x8c, 0xe1, 0xff, 0xff] (.call (.rel (-7796))),
   encoding [0x49, 0x89, 0xc4] (.mov .q (.reg .r12) (.reg .rax)),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x4c, 0x89, 0xe6] (.mov .q (.reg .rsi) (.reg .r12)),
   encoding [0xe8, 0x2e, 0xeb, 0xff, 0xff] (.call (.rel (-5330))),
   encoding [0x4c, 0x89, 0xff] (.mov .q (.reg .rdi) (.reg .r15)),
   encoding [0x4c, 0x89, 0xe6] (.mov .q (.reg .rsi) (.reg .r12)),
   encoding [0xe8, 0x03, 0xec, 0xff, 0xff] (.call (.rel (-5117))),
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
  [0, 1, 2, 4, 6, 8, 10, 14, 17, 24, 28, 31, 34, 39, 42, 44, 47, 54, 59, 66, 73, 78, 81, 83, 87, 90, 95, 98, 103, 105, 108, 111, 114, 116, 121, 124, 127, 129, 132, 135, 138, 143, 148, 151, 154, 157, 162, 165, 168, 173, 177, 179, 181, 183, 185, 186, 187]
abbrev Site := Fin 57
def sitePC (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 offsets[i.val]!
def instructionAt (i : Site) : Instr := instructions[i.val]!
def memoryImage (base : Address) (m : Mem) : List UInt8 :=
  (List.range Image.x86_64.length).map (fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i)))
def ImageLoaded (base : Address) (m : Mem) : Prop := memoryImage base m = Image.x86_64
def fetch (base : Address) (s : Cpu) : Option Instr :=
  let off := (s.rip - base).toNat
  if off ∈ offsets then decode ((memoryImage base s.mem).drop off) else none

end Discv5.OnMessagePacket.X86_64
