import Models.Discv5ActionX86_64
import Reference.Discv5Wakeup

namespace Discv5.Wakeup.X86_64

open X86 Discv5.Baseline

def image : List UInt8 :=
  [0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x48, 0x83, 0xec, 0x08,
   0x49, 0x89, 0xff, 0x49, 0x8b, 0x5f, 0x08, 0x48, 0x8b, 0xab, 0xa0, 0x00, 0x00, 0x00,
   0x48, 0x8b, 0x83, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x74, 0x07, 0x48, 0x39,
   0xe8, 0x48, 0x0f, 0x42, 0xe8, 0x48, 0x8d, 0x8b, 0xb0, 0x8e, 0x03, 0x00, 0xba, 0x20,
   0x00, 0x00, 0x00, 0x80, 0x79, 0x7c, 0x00, 0x74, 0x0e, 0x48, 0x8b, 0x81, 0x80, 0x00,
   0x00, 0x00, 0x48, 0x39, 0xe8, 0x48, 0x0f, 0x42, 0xe8, 0x48, 0x81, 0xc1, 0x98, 0x00,
   0x00, 0x00, 0x48, 0xff, 0xca, 0x75, 0xe0, 0x4c, 0x89, 0xff, 0xbe, 0x06, 0x00, 0x00,
   0x00, 0xba, 0x18, 0x00, 0x00, 0x00, 0xe8, 0x73, 0xd5, 0xff, 0xff, 0x48, 0x85, 0xc0,
   0x74, 0x04, 0x48, 0x89, 0x68, 0x10, 0x48, 0x83, 0xc4, 0x08, 0x41, 0x5f, 0x41, 0x5e,
   0x41, 0x5d, 0x41, 0x5c, 0x5d, 0x5b, 0xc3]

abbrev Site := Fin 40
abbrev Access := Discv5.Action.X86_64.Access
def observe (s : Cpu) (i : Instr) : Access :=
  match i.op with
  | .bin .cmp .b (.mem a) (.imm _) =>
    ⟨s.rip, i.len, some (a.addr s (s.rip + BitVec.ofNat 64 i.len), 1), none⟩
  | _ => Discv5.Action.X86_64.observe s i

private def ea (base : GPR) (disp : Address) : Ea := {base := some base, disp}
private def word (base : GPR) (disp : Address) : Operand := .mem (ea base disp)
private def low (b : UInt8) : Address := b.toBitVec.signExtend 64
private def imm32 (a b c d : UInt8) : BitVec 32 := d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec

def decode : List UInt8 → Option Instr
  | 0x49 :: 0x8b :: 0x5f :: d :: _ => some ⟨.mov .q (.reg .rbx) (word .r15 (low d)), 4⟩
  | 0x48 :: 0x8b :: 0xab :: a :: b :: c :: d :: _ =>
    some ⟨.mov .q (.reg .rbp) (word .rbx ((imm32 a b c d).signExtend 64)), 7⟩
  | 0x48 :: 0x8b :: 0x83 :: a :: b :: c :: d :: _ =>
    some ⟨.mov .q (.reg .rax) (word .rbx ((imm32 a b c d).signExtend 64)), 7⟩
  | 0x48 :: 0x85 :: 0xc0 :: _ => some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | 0x74 :: d :: _ => some ⟨.jcc .e (low d), 2⟩
  | 0x48 :: 0x39 :: 0xe8 :: _ => some ⟨.bin .cmp .q (.reg .rax) (.reg .rbp), 3⟩
  | 0x48 :: 0x0f :: 0x42 :: 0xe8 :: _ => some ⟨.cmov .b .q .rbp (.reg .rax), 4⟩
  | 0x48 :: 0x8d :: 0x8b :: a :: b :: c :: d :: _ =>
    some ⟨.lea .q .rcx (ea .rbx ((imm32 a b c d).signExtend 64)), 7⟩
  | 0xba :: a :: b :: c :: d :: _ => some ⟨.mov .d (.reg .rdx) (.imm ((imm32 a b c d).zeroExtend 64)), 5⟩
  | 0x80 :: 0x79 :: d :: n :: _ => some ⟨.bin .cmp .b (word .rcx (low d)) (.imm (low n)), 4⟩
  | 0x48 :: 0x8b :: 0x81 :: a :: b :: c :: d :: _ =>
    some ⟨.mov .q (.reg .rax) (word .rcx ((imm32 a b c d).signExtend 64)), 7⟩
  | 0x48 :: 0x81 :: 0xc1 :: a :: b :: c :: d :: _ =>
    some ⟨.bin .add .q (.reg .rcx) (.imm ((imm32 a b c d).signExtend 64)), 7⟩
  | 0x48 :: 0xff :: 0xca :: _ => some ⟨.un .dec .q (.reg .rdx), 3⟩
  | 0x75 :: d :: _ => some ⟨.jcc .ne (low d), 2⟩
  | 0x4c :: 0x89 :: 0xff :: _ => some ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
  | 0xbe :: a :: b :: c :: d :: _ => some ⟨.mov .d (.reg .rsi) (.imm ((imm32 a b c d).zeroExtend 64)), 5⟩
  | 0x48 :: 0x89 :: 0x68 :: d :: _ => some ⟨.mov .q (word .rax (low d)) (.reg .rbp), 4⟩
  | bytes => Discv5.Action.X86_64.decode bytes

def instructions : List Instr :=
  [⟨.push .q (.reg .rbx), 1⟩, ⟨.push .q (.reg .rbp), 1⟩, ⟨.push .q (.reg .r12), 2⟩,
   ⟨.push .q (.reg .r13), 2⟩, ⟨.push .q (.reg .r14), 2⟩, ⟨.push .q (.reg .r15), 2⟩,
   ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩, ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩,
   ⟨.mov .q (.reg .rbx) (word .r15 8), 4⟩, ⟨.mov .q (.reg .rbp) (word .rbx 160), 7⟩,
   ⟨.mov .q (.reg .rax) (word .rbx 168), 7⟩, ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩,
   ⟨.jcc .e 7, 2⟩, ⟨.bin .cmp .q (.reg .rax) (.reg .rbp), 3⟩, ⟨.cmov .b .q .rbp (.reg .rax), 4⟩,
   ⟨.lea .q .rcx (ea .rbx 233136), 7⟩, ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩,
   ⟨.bin .cmp .b (word .rcx 124) (.imm 0), 4⟩, ⟨.jcc .e 14, 2⟩,
   ⟨.mov .q (.reg .rax) (word .rcx 128), 7⟩, ⟨.bin .cmp .q (.reg .rax) (.reg .rbp), 3⟩,
   ⟨.cmov .b .q .rbp (.reg .rax), 4⟩, ⟨.bin .add .q (.reg .rcx) (.imm 152), 7⟩,
   ⟨.un .dec .q (.reg .rdx), 3⟩, ⟨.jcc .ne (-32#64), 2⟩, ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩,
   ⟨.mov .d (.reg .rsi) (.imm 6), 5⟩, ⟨.mov .d (.reg .rdx) (.imm 24), 5⟩, ⟨.call (.rel (-10893#64)), 5⟩,
   ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩, ⟨.jcc .e 4, 2⟩, ⟨.mov .q (word .rax 16) (.reg .rbp), 4⟩,
   ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩, ⟨.pop .q (.reg .r15), 2⟩, ⟨.pop .q (.reg .r14), 2⟩,
   ⟨.pop .q (.reg .r13), 2⟩, ⟨.pop .q (.reg .r12), 2⟩, ⟨.pop .q (.reg .rbp), 1⟩,
   ⟨.pop .q (.reg .rbx), 1⟩, ⟨.ret, 1⟩]

def offsets : List Nat :=
  [0,1,2,4,6,8,10,14,17,21,28,35,38,40,43,47,54,59,63,65,72,75,79,86,89,91,94,99,104,
   109,112,114,118,122,124,126,128,130,131,132]

def memoryImage (base : Address) (mem : Mem) : List UInt8 :=
  (List.range image.length).map fun i => UInt8.ofBitVec (mem.read (base + BitVec.ofNat 64 i))

def ImageLoaded (base : Address) (mem : Mem) : Prop := memoryImage base mem = image

def fetch (base : Address) (s : Cpu) : Option Instr :=
  let offset := (s.rip - base).toNat
  if offset ∈ offsets then decode ((memoryImage base s.mem).drop offset) else none

def sitePC (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 offsets[i.val]!
def actionPC (base : Address) : Address := base - 10784#64
def actionResume (base : Address) : Address := sitePC base 29

inductive Replay (base stop : Address) : Cpu → List Access → Cpu → Prop where
  | done (s : Cpu) : Replay base stop s [] s
  | next {s final : Cpu} {i : Instr} {tail : List Access} :
    s.ms = none → s.rip ≠ stop → fetch base s = some i →
    Replay base stop (step i s) tail final → Replay base stop s (observe s i :: tail) final

end Discv5.Wakeup.X86_64
