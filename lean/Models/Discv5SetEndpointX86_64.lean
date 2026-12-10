import X86.Semantics
import Models.Discv5SetEndpointX86_64Image
import Proofs.Baseline
import Reference.Discv5SetEndpointABI

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline

private def ea (base : GPR) (disp : Address) : Ea := {base := some base, disp}
private def mem (base : GPR) (disp : Address) : Operand := .mem (ea base disp)
private def rip (disp : Address) : Ea := {ripRel := true, disp}
private def encoding (bytes : List UInt8) (op : Op) : List UInt8 × Instr := (bytes, ⟨op, bytes.length⟩)

def encodings : List (List UInt8 × Instr) :=
  [encoding [0x53] (.push .q (.reg .rbx)),
   encoding [0x55] (.push .q (.reg .rbp)),
   encoding [0x41, 0x54] (.push .q (.reg .r12)),
   encoding [0x41, 0x55] (.push .q (.reg .r13)),
   encoding [0x41, 0x56] (.push .q (.reg .r14)),
   encoding [0x41, 0x57] (.push .q (.reg .r15)),
   encoding [0x48, 0x83, 0xec, 0x18] (.bin .sub .q (.reg .rsp) (.imm 24)),
   encoding [0x48, 0x89, 0xfb] (.mov .q (.reg .rbx) (.reg .rdi)),
   encoding [0x48, 0x89, 0xf5] (.mov .q (.reg .rbp) (.reg .rsi)),
   encoding [0x45, 0x31, 0xff] (.bin .xor .d (.reg .r15) (.reg .r15)),
   encoding [0x48, 0x8b, 0x45, 0x08] (.mov .q (.reg .rax) (mem .rbp 8)),
   encoding [0x48, 0x83, 0xf8, 0x04] (.bin .cmp .q (.reg .rax) (.imm 4)),
   encoding [0x75, 0x30] (.jcc .ne 48),
   encoding [0x48, 0x89, 0xdf] (.mov .q (.reg .rdi) (.reg .rbx)),
   encoding [0x48, 0x8d, 0x35, 0x49, 0xf1, 0xff, 0xff] (.lea .q .rsi (rip (-3767))),
   encoding [0xba, 0x02, 0x00, 0x00, 0x00] (.mov .d (.reg .rdx) (.imm 2)),
   encoding [0x48, 0x8d, 0x4d, 0x10] (.lea .q .rcx (ea .rbp 16)),
   encoding [0x41, 0xb8, 0x04, 0x00, 0x00, 0x00] (.mov .d (.reg .r8) (.imm 4)),
   encoding [0xe8, 0x41, 0xfd, 0xff, 0xff] (.call (.rel (-703))),
   encoding [0x49, 0x09, 0xc7] (.bin .or .q (.reg .r15) (.reg .rax)),
   encoding [0x4c, 0x8d, 0x25, 0x2f, 0xf1, 0xff, 0xff] (.lea .q .r12 (rip (-3793))),
   encoding [0x41, 0xbd, 0x03, 0x00, 0x00, 0x00] (.mov .d (.reg .r13) (.imm 3)),
   encoding [0xeb, 0x34] (.jmp (.rel 52)),
   encoding [0x48, 0x83, 0xf8, 0x06] (.bin .cmp .q (.reg .rax) (.imm 6)),
   encoding [0x75, 0x6f] (.jcc .ne 111),
   encoding [0x48, 0x89, 0xdf] (.mov .q (.reg .rdi) (.reg .rbx)),
   encoding [0x48, 0x8d, 0x35, 0x1b, 0xf1, 0xff, 0xff] (.lea .q .rsi (rip (-3813))),
   encoding [0xba, 0x03, 0x00, 0x00, 0x00] (.mov .d (.reg .rdx) (.imm 3)),
   encoding [0x48, 0x8d, 0x4d, 0x10] (.lea .q .rcx (ea .rbp 16)),
   encoding [0x41, 0xb8, 0x10, 0x00, 0x00, 0x00] (.mov .d (.reg .r8) (.imm 16)),
   encoding [0xe8, 0x0b, 0xfd, 0xff, 0xff] (.call (.rel (-757))),
   encoding [0x49, 0x09, 0xc7] (.bin .or .q (.reg .r15) (.reg .rax)),
   encoding [0x4c, 0x8d, 0x25, 0x01, 0xf1, 0xff, 0xff] (.lea .q .r12 (rip (-3839))),
   encoding [0x41, 0xbd, 0x04, 0x00, 0x00, 0x00] (.mov .d (.reg .r13) (.imm 4)),
   encoding [0x48, 0x8b, 0x75, 0x00] (.mov .q (.reg .rsi) (mem .rbp 0)),
   encoding [0x48, 0x85, 0xf6] (.bin .test .q (.reg .rsi) (.reg .rsi)),
   encoding [0x74, 0x38] (.jcc .e 56),
   encoding [0x41, 0xbe, 0x02, 0x00, 0x00, 0x00] (.mov .d (.reg .r14) (.imm 2)),
   encoding [0xb8, 0x01, 0x00, 0x00, 0x00] (.mov .d (.reg .rax) (.imm 1)),
   encoding [0x48, 0x81, 0xfe, 0x00, 0x01, 0x00, 0x00] (.bin .cmp .q (.reg .rsi) (.imm 256)),
   encoding [0x4c, 0x0f, 0x42, 0xf0] (.cmov .b .q .r14 (.reg .rax)),
   encoding [0x48, 0x89, 0xe7] (.mov .q (.reg .rdi) (.reg .rsp)),
   encoding [0x4c, 0x89, 0xf2] (.mov .q (.reg .rdx) (.reg .r14)),
   encoding [0xe8, 0x11, 0xe9, 0xff, 0xff] (.call (.rel (-5871))),
   encoding [0x48, 0x89, 0xdf] (.mov .q (.reg .rdi) (.reg .rbx)),
   encoding [0x4c, 0x89, 0xe6] (.mov .q (.reg .rsi) (.reg .r12)),
   encoding [0x4c, 0x89, 0xea] (.mov .q (.reg .rdx) (.reg .r13)),
   encoding [0x48, 0x89, 0xe1] (.mov .q (.reg .rcx) (.reg .rsp)),
   encoding [0x4d, 0x89, 0xf0] (.mov .q (.reg .r8) (.reg .r14)),
   encoding [0xe8, 0xbd, 0xfc, 0xff, 0xff] (.call (.rel (-835))),
   encoding [0x49, 0x09, 0xc7] (.bin .or .q (.reg .r15) (.reg .rax)),
   encoding [0x4c, 0x89, 0xf8] (.mov .q (.reg .rax) (.reg .r15)),
   encoding [0x48, 0x83, 0xc4, 0x18] (.bin .add .q (.reg .rsp) (.imm 24)),
   encoding [0x41, 0x5f] (.pop .q (.reg .r15)),
   encoding [0x41, 0x5e] (.pop .q (.reg .r14)),
   encoding [0x41, 0x5d] (.pop .q (.reg .r13)),
   encoding [0x41, 0x5c] (.pop .q (.reg .r12)),
   encoding [0x5d] (.pop .q (.reg .rbp)),
   encoding [0x5b] (.pop .q (.reg .rbx)),
   encoding [0xc3] (.ret)]

def instructions : List Instr := encodings.map Prod.snd
def decode (bytes : List UInt8) : Option Instr :=
  (encodings.find? fun form => bytes.take form.1.length == form.1).map Prod.snd

def offsets : List Nat := [0, 1, 2, 4, 6, 8, 10, 14, 17, 20, 23, 27, 31, 33, 36, 43, 48, 52, 58, 63, 66, 73, 79, 81, 85, 87, 90, 97, 102, 106, 112, 117, 120, 127, 133, 137, 140, 142, 148, 153, 160, 164, 167, 170, 175, 178, 181, 184, 187, 190, 195, 198, 201, 205, 207, 209, 211, 213, 214, 215]
abbrev Site := Fin 60
def sitePC (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 offsets[i.val]!
def instructionAt (i : Site) : Instr := instructions[i.val]!
def entrySetTarget (base : Address) : Address := base - 640#64
def storeBETarget (base : Address) : Address := base - 5696#64

def memoryImage (base : Address) (m : Mem) : List UInt8 :=
  (List.range Image.x86_64.length).map (fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i)))
def ImageLoaded (base : Address) (m : Mem) : Prop := memoryImage base m = Image.x86_64
def fetch (base : Address) (s : Cpu) : Option Instr :=
  let off := (s.rip - base).toNat
  if off ∈ offsets then decode ((memoryImage base s.mem).drop off) else none

end Discv5.SetEndpoint.X86_64
