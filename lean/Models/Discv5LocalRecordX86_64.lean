import Models.Discv5ActionX86_64
import Requirements.Discv5CopyX86_64
import Reference.Discv5LocalRecord

namespace Discv5.LocalRecord.X86_64

open X86 Discv5.Baseline
open Discv5.Reference.ResultRecord (localLengthOffset localRecordOffset)

def image : List UInt8 :=
  [0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x48, 0x83, 0xec, 0x08,
   0x48, 0x89, 0xfb, 0x48, 0x89, 0xf5, 0xb8, 0x01, 0x00, 0x00, 0x00,
   0x4c, 0x8b, 0xa3, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x4d, 0x00, 0x48, 0x83, 0xe9, 0x18,
   0x72, 0x26, 0x4c, 0x39, 0xe1, 0x72, 0x21, 0x48, 0xc7, 0x45, 0x08, 0x18, 0x00, 0x00, 0x00,
   0x4c, 0x89, 0x65, 0x10, 0x48, 0x8d, 0x7d, 0x18, 0x48, 0x8d, 0xb3, 0xc0, 0x00, 0x00, 0x00,
   0x4c, 0x89, 0xe2, 0xe8, 0xd2, 0xf5, 0xff, 0xff, 0x31, 0xc0, 0x48, 0x83, 0xc4, 0x08,
   0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5d, 0x5b, 0xc3]

def offsets : List Nat :=
  [0, 1, 2, 4, 6, 8, 10, 14, 17, 20, 25, 32, 36, 40, 42, 45, 47, 55, 59, 63, 70,
   73, 78, 80, 84, 86, 88, 90, 92, 93, 94]

abbrev Site := Fin 31

private def disp8 (n : UInt8) : Address := n.toBitVec.signExtend 64

private def disp32 (a b c d : UInt8) : Address :=
  (d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec).signExtend 64

private def word (base : GPR) (off : Address) : Operand := .mem {base := some base, disp := off}

def decode : List UInt8 → Option Instr
  | 0x48 :: 0x89 :: 0xfb :: _ => some ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩
  | 0x48 :: 0x89 :: 0xf5 :: _ => some ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩
  | 0xb8 :: a :: b :: c :: d :: _ => some ⟨.mov .d (.reg .rax) (.imm (disp32 a b c d)), 5⟩
  | 0x4c :: 0x8b :: 0xa3 :: a :: b :: c :: d :: _ =>
    some ⟨.mov .q (.reg .r12) (word .rbx (disp32 a b c d)), 7⟩
  | 0x48 :: 0x8b :: 0x4d :: d :: _ => some ⟨.mov .q (.reg .rcx) (word .rbp (disp8 d)), 4⟩
  | 0x48 :: 0x83 :: 0xe9 :: d :: _ => some ⟨.bin .sub .q (.reg .rcx) (.imm (disp8 d)), 4⟩
  | 0x4c :: 0x39 :: 0xe1 :: _ => some ⟨.bin .cmp .q (.reg .rcx) (.reg .r12), 3⟩
  | 0x48 :: 0xc7 :: 0x45 :: d :: a :: b :: c :: e :: _ =>
    some ⟨.mov .q (word .rbp (disp8 d)) (.imm (disp32 a b c e)), 8⟩
  | 0x4c :: 0x89 :: 0x65 :: d :: _ => some ⟨.mov .q (word .rbp (disp8 d)) (.reg .r12), 4⟩
  | 0x48 :: 0x8d :: 0x7d :: d :: _ => some ⟨.lea .q .rdi {base := some .rbp, disp := disp8 d}, 4⟩
  | 0x48 :: 0x8d :: 0xb3 :: a :: b :: c :: d :: _ =>
    some ⟨.lea .q .rsi {base := some .rbx, disp := disp32 a b c d}, 7⟩
  | 0x4c :: 0x89 :: 0xe2 :: _ => some ⟨.mov .q (.reg .rdx) (.reg .r12), 3⟩
  | bytes => Discv5.Action.X86_64.decode bytes

def instructions : List Instr :=
  [⟨.push .q (.reg .rbx), 1⟩, ⟨.push .q (.reg .rbp), 1⟩, ⟨.push .q (.reg .r12), 2⟩,
   ⟨.push .q (.reg .r13), 2⟩, ⟨.push .q (.reg .r14), 2⟩, ⟨.push .q (.reg .r15), 2⟩,
   ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩, ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩,
   ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩, ⟨.mov .d (.reg .rax) (.imm 1), 5⟩,
   ⟨.mov .q (.reg .r12) (word .rbx 184), 7⟩, ⟨.mov .q (.reg .rcx) (word .rbp 0), 4⟩,
   ⟨.bin .sub .q (.reg .rcx) (.imm 24), 4⟩, ⟨.jcc .b 38, 2⟩,
   ⟨.bin .cmp .q (.reg .rcx) (.reg .r12), 3⟩, ⟨.jcc .b 33, 2⟩,
   ⟨.mov .q (word .rbp 8) (.imm 24), 8⟩, ⟨.mov .q (word .rbp 16) (.reg .r12), 4⟩,
   ⟨.lea .q .rdi {base := some .rbp, disp := 24}, 4⟩,
   ⟨.lea .q .rsi {base := some .rbx, disp := 192}, 7⟩,
   ⟨.mov .q (.reg .rdx) (.reg .r12), 3⟩, ⟨.call (.rel (-2606#64)), 5⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩, ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩,
   ⟨.pop .q (.reg .r15), 2⟩, ⟨.pop .q (.reg .r14), 2⟩, ⟨.pop .q (.reg .r13), 2⟩,
   ⟨.pop .q (.reg .r12), 2⟩, ⟨.pop .q (.reg .rbp), 1⟩, ⟨.pop .q (.reg .rbx), 1⟩, ⟨.ret, 1⟩]

def memoryImage (base : Address) (mem : Mem) : List UInt8 :=
  (List.range image.length).map fun i => UInt8.ofBitVec (mem.read (base + BitVec.ofNat 64 i))

def ImageLoaded (base : Address) (mem : Mem) : Prop := memoryImage base mem = image

def fetch (base : Address) (s : Cpu) : Option Instr :=
  let offset := (s.rip - base).toNat
  if offset ∈ offsets then decode ((memoryImage base s.mem).drop offset) else none

def sitePC (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 offsets[i]!
def copyPC (base : Address) : Address := base - 2528#64

abbrev Access := Discv5.Action.X86_64.Access
abbrev observe := Discv5.Action.X86_64.observe

inductive Replay (base stop : Address) : Cpu → List Access → Cpu → Prop where
  | done (s : Cpu) : Replay base stop s [] s
  | next {s t : Cpu} {i : Instr} {rest : List Access} :
      s.ms = none → s.rip ≠ stop → fetch base s = some i →
      Replay base stop (step i s) rest t → Replay base stop s (observe s i :: rest) t

end Discv5.LocalRecord.X86_64
