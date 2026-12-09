import X86.Semantics
import Models.Discv5EntrySetX86_64Image
import Proofs.Baseline
import Reference.Discv5EntrySet

namespace Discv5.EntrySet.X86_64

open X86 Discv5.Baseline

private def ea (base : GPR) (disp : Address) : Ea := {base := some base, disp}
private def mem (base : GPR) (disp : Address) : Operand := .mem (ea base disp)
private def indexed (base index : GPR) (disp : Address) : Ea := {base := some base, index := some index, disp}
private def encoding (bytes : List UInt8) (op : Op) : List UInt8 × Instr := (bytes, ⟨op,bytes.length⟩)

/-- Long-mode encodings restricted to this function. Each form binds all
consumed bytes, including ModRM, SIB, displacement and immediate bytes. -/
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
   encoding [0x49, 0x89, 0xd4] (.mov .q (.reg .r12) (.reg .rdx)),
   encoding [0x49, 0x89, 0xcd] (.mov .q (.reg .r13) (.reg .rcx)),
   encoding [0x4d, 0x89, 0xc6] (.mov .q (.reg .r14) (.reg .r8)),
   encoding [0x48, 0x8b, 0x83, 0xf0, 0x01, 0x00, 0x00] (.mov .q (.reg .rax) (mem .rbx 496)),
   encoding [0x48, 0x89, 0x04, 0x24] (.mov .q (mem .rsp 0) (.reg .rax)),
   encoding [0x45, 0x31, 0xff] (.bin .xor .d (.reg .r15) (.reg .r15)),
   encoding [0x4c, 0x3b, 0x3c, 0x24] (.bin .cmp .q (.reg .r15) (mem .rsp 0)),
   encoding [0x73, 0x3f] (.jcc .ae 63),
   encoding [0x49, 0x6b, 0xc7, 0x60] (.imulr .q .rax (.reg .r15) (some 96)),
   encoding [0x4c, 0x8d, 0x84, 0x03, 0xf8, 0x01, 0x00, 0x00] (.lea .q .r8 (indexed .rbx .rax 504)),
   encoding [0x45, 0x0f, 0xb6, 0x08] (.movx .zero .d .b .r9 (mem .r8 0)),
   encoding [0x4d, 0x8d, 0x50, 0x08] (.lea .q .r10 (ea .r8 8)),
   encoding [0x31, 0xc9] (.bin .xor .d (.reg .rcx) (.reg .rcx)),
   encoding [0x4c, 0x39, 0xc9] (.bin .cmp .q (.reg .rcx) (.reg .r9)),
   encoding [0x73, 0x1a] (.jcc .ae 26),
   encoding [0x4c, 0x39, 0xe1] (.bin .cmp .q (.reg .rcx) (.reg .r12)),
   encoding [0x73, 0x2c] (.jcc .ae 44),
   encoding [0x41, 0x0f, 0xb6, 0x04, 0x0a] (.movx .zero .d .b .rax (.mem (indexed .r10 .rcx 0))),
   encoding [0x0f, 0xb6, 0x54, 0x0d, 0x00] (.movx .zero .d .b .rdx (.mem (indexed .rbp .rcx 0))),
   encoding [0x39, 0xd0] (.bin .cmp .d (.reg .rax) (.reg .rdx)),
   encoding [0x72, 0x0c] (.jcc .b 12),
   encoding [0x77, 0x1c] (.jcc .a 28),
   encoding [0x48, 0xff, 0xc1] (.un .inc .q (.reg .rcx)),
   encoding [0xeb, 0xe1] (.jmp (.rel (-31))),
   encoding [0x4d, 0x39, 0xe1] (.bin .cmp .q (.reg .r9) (.reg .r12)),
   encoding [0x74, 0x5f] (.jcc .e 95),
   encoding [0x49, 0xff, 0xc7] (.un .inc .q (.reg .r15)),
   encoding [0xeb, 0xbb] (.jmp (.rel (-69))),
   encoding [0x48, 0x83, 0x3c, 0x24, 0x10] (.bin .cmp .q (mem .rsp 0) (.imm 16)),
   encoding [0x0f, 0x83, 0x8e, 0x00, 0x00, 0x00] (.jcc .ae 142),
   encoding [0xeb, 0x3e] (.jmp (.rel 62)),
   encoding [0x48, 0x83, 0x3c, 0x24, 0x10] (.bin .cmp .q (mem .rsp 0) (.imm 16)),
   encoding [0x0f, 0x83, 0x81, 0x00, 0x00, 0x00] (.jcc .ae 129),
   encoding [0x48, 0x8b, 0x04, 0x24] (.mov .q (.reg .rax) (mem .rsp 0)),
   encoding [0x48, 0x89, 0x44, 0x24, 0x08] (.mov .q (mem .rsp 8) (.reg .rax)),
   encoding [0x4c, 0x39, 0x7c, 0x24, 0x08] (.bin .cmp .q (mem .rsp 8) (.reg .r15)),
   encoding [0x76, 0x23] (.jcc .be 35),
   encoding [0x48, 0x6b, 0x44, 0x24, 0x08, 0x60] (.imulr .q .rax (mem .rsp 8) (some 96)),
   encoding [0x48, 0x8d, 0xbc, 0x03, 0xf8, 0x01, 0x00, 0x00] (.lea .q .rdi (indexed .rbx .rax 504)),
   encoding [0x48, 0x8d, 0x77, 0xa0] (.lea .q .rsi (ea .rdi (-96))),
   encoding [0xba, 0x60, 0x00, 0x00, 0x00] (.mov .d (.reg .rdx) (.imm 96)),
   encoding [0xe8, 0xdc, 0xea, 0xff, 0xff] (.call (.rel (-5412))),
   encoding [0x48, 0xff, 0x4c, 0x24, 0x08] (.un .dec .q (mem .rsp 8)),
   encoding [0xeb, 0xd6] (.jmp (.rel (-42))),
   encoding [0x48, 0xff, 0x04, 0x24] (.un .inc .q (mem .rsp 0)),
   encoding [0x48, 0x8b, 0x04, 0x24] (.mov .q (.reg .rax) (mem .rsp 0)),
   encoding [0x48, 0x89, 0x83, 0xf0, 0x01, 0x00, 0x00] (.mov .q (mem .rbx 496) (.reg .rax)),
   encoding [0x49, 0x6b, 0xc7, 0x60] (.imulr .q .rax (.reg .r15) (some 96)),
   encoding [0x48, 0x8d, 0x84, 0x03, 0xf8, 0x01, 0x00, 0x00] (.lea .q .rax (indexed .rbx .rax 504)),
   encoding [0x48, 0x89, 0x44, 0x24, 0x10] (.mov .q (mem .rsp 16) (.reg .rax)),
   encoding [0x44, 0x88, 0x20] (.mov .b (mem .rax 0) (.reg .r12)),
   encoding [0x44, 0x88, 0x70, 0x01] (.mov .b (mem .rax 1) (.reg .r14)),
   encoding [0x48, 0x8d, 0x78, 0x08] (.lea .q .rdi (ea .rax 8)),
   encoding [0x48, 0x89, 0xee] (.mov .q (.reg .rsi) (.reg .rbp)),
   encoding [0x4c, 0x89, 0xe2] (.mov .q (.reg .rdx) (.reg .r12)),
   encoding [0xe8, 0x9f, 0xea, 0xff, 0xff] (.call (.rel (-5473))),
   encoding [0x48, 0x8b, 0x44, 0x24, 0x10] (.mov .q (.reg .rax) (mem .rsp 16)),
   encoding [0x48, 0x8d, 0x78, 0x18] (.lea .q .rdi (ea .rax 24)),
   encoding [0x4c, 0x89, 0xee] (.mov .q (.reg .rsi) (.reg .r13)),
   encoding [0x4c, 0x89, 0xf2] (.mov .q (.reg .rdx) (.reg .r14)),
   encoding [0xe8, 0x8b, 0xea, 0xff, 0xff] (.call (.rel (-5493))),
   encoding [0x31, 0xc0] (.bin .xor .d (.reg .rax) (.reg .rax)),
   encoding [0xeb, 0x05] (.jmp (.rel 5)),
   encoding [0xb8, 0x01, 0x00, 0x00, 0x00] (.mov .d (.reg .rax) (.imm 1)),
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

def offsets : List Nat :=
  [0, 1, 2, 4, 6, 8, 10, 14, 17, 20, 23, 26, 29, 36, 40, 43,
   47, 49, 53, 61, 65, 69, 71, 74, 76, 79, 81, 86, 91, 93, 95, 97,
   100, 102, 105, 107, 110, 112, 117, 123, 125, 130, 136, 140, 145, 150, 152, 158,
   166, 170, 175, 180, 185, 187, 191, 195, 202, 206, 214, 219, 222, 226, 230, 233,
   236, 241, 246, 250, 253, 256, 261, 263, 265, 270, 274, 276, 278, 280, 282, 283,
   284]

abbrev Site := Fin 81
def sitePC (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 offsets[i.val]!
def instructionAt (i : Site) : Instr := instructions[i.val]!
def copyTarget (base : Address) : Address := base - 5232#64

def memoryImage (base : Address) (m : Mem) : List UInt8 :=
  (List.range Image.x86_64.length).map (fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i)))

def ImageLoaded (base : Address) (m : Mem) : Prop := memoryImage base m = Image.x86_64
def fetch (base : Address) (s : Cpu) : Option Instr :=
  let off := (s.rip - base).toNat
  if off ∈ offsets then decode ((memoryImage base s.mem).drop off) else none

structure Access where
  fetch : Address
  width : Nat
  read : Option (Address × Nat) := none
  write : Option (Address × Nat) := none

def observe (s : Cpu) (i : Instr) : Access :=
  let next := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .mov .q (.reg _) (.mem a) | .bin .cmp .q (.reg _) (.mem a) | .bin .cmp .q (.mem a) _
  | .imulr .q _ (.mem a) _ => ⟨s.rip, i.len, some (a.addr s next,8), none⟩
  | .movx .zero .d .b _ (.mem a) => ⟨s.rip, i.len, some (a.addr s next,1), none⟩
  | .mov .q (.mem a) _ => ⟨s.rip, i.len, none, some (a.addr s next,8)⟩
  | .mov .b (.mem a) _ => ⟨s.rip, i.len, none, some (a.addr s next,1)⟩
  | .un .inc .q (.mem a) | .un .dec .q (.mem a) =>
    ⟨s.rip, i.len, some (a.addr s next,8), some (a.addr s next,8)⟩
  | .push .q _ | .call (.rel _) => ⟨s.rip,i.len,none,some (s.regs.rsp-8#64,8)⟩
  | .pop .q _ | .ret => ⟨s.rip,i.len,some (s.regs.rsp,8),none⟩
  | _ => ⟨s.rip,i.len,none,none⟩

end Discv5.EntrySet.X86_64
