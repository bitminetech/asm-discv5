import X86.Semantics

namespace Discv5.ShellClock.X86_64.Linux
open X86

def image : List UInt8 :=
  [0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x48, 0x83, 0xec, 0x08,
   0x48, 0x89, 0xfb, 0xbd, 0x08, 0, 0, 0, 0xe8, 0xa5, 0xff, 0xff, 0xff,
   0x48, 0x85, 0xc0, 0x74, 0x1d, 0x48, 0x89, 0x03, 0x48, 0x8d, 0x7b, 0x08,
   0xbe, 0x20, 0, 0, 0, 0x31, 0xd2, 0xb8, 0x3e, 0x01, 0, 0, 0x0f, 0x05,
   0x48, 0x83, 0xf8, 0x20, 0x75, 0x02, 0x31, 0xed, 0x48, 0x89, 0xe8,
   0x48, 0x83, 0xc4, 0x08, 0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d,
   0x41, 0x5c, 0x5d, 0x5b, 0xc3]

inductive Native where
  | user (instruction : Instr)
  | randomTrap
  deriving DecidableEq

def Native.length : Native → Nat
  | .user insn => insn.len
  | .randomTrap => 2

def imm32 (a b c d : UInt8) : Val :=
  ((d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec).signExtend 64)

def decode : List UInt8 → Option Native
  | 0x53 :: _ => some (.user ⟨.push .q (.reg .rbx), 1⟩)
  | 0x55 :: _ => some (.user ⟨.push .q (.reg .rbp), 1⟩)
  | 0x41 :: 0x54 :: _ => some (.user ⟨.push .q (.reg .r12), 2⟩)
  | 0x41 :: 0x55 :: _ => some (.user ⟨.push .q (.reg .r13), 2⟩)
  | 0x41 :: 0x56 :: _ => some (.user ⟨.push .q (.reg .r14), 2⟩)
  | 0x41 :: 0x57 :: _ => some (.user ⟨.push .q (.reg .r15), 2⟩)
  | 0x48 :: 0x83 :: 0xec :: n :: _ => some (.user ⟨.bin .sub .q (.reg .rsp) (.imm (n.toBitVec.signExtend 64)), 4⟩)
  | 0x48 :: 0x89 :: 0xfb :: _ => some (.user ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩)
  | 0xbd :: a :: b :: c :: d :: _ => some (.user ⟨.mov .d (.reg .rbp) (.imm (imm32 a b c d)), 5⟩)
  | 0xe8 :: a :: b :: c :: d :: _ => some (.user ⟨.call (.rel (imm32 a b c d)), 5⟩)
  | 0x48 :: 0x85 :: 0xc0 :: _ => some (.user ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩)
  | 0x74 :: n :: _ => some (.user ⟨.jcc .e (n.toBitVec.signExtend 64), 2⟩)
  | 0x48 :: 0x89 :: 0x03 :: _ => some (.user ⟨.mov .q (.mem {base := some .rbx}) (.reg .rax), 3⟩)
  | 0x48 :: 0x8d :: 0x7b :: n :: _ => some (.user ⟨.lea .q .rdi {base := some .rbx, disp := n.toBitVec.signExtend 64}, 4⟩)
  | 0xbe :: a :: b :: c :: d :: _ => some (.user ⟨.mov .d (.reg .rsi) (.imm (imm32 a b c d)), 5⟩)
  | 0x31 :: 0xd2 :: _ => some (.user ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩)
  | 0xb8 :: a :: b :: c :: d :: _ => some (.user ⟨.mov .d (.reg .rax) (.imm (imm32 a b c d)), 5⟩)
  | 0x0f :: 0x05 :: _ => some .randomTrap
  | 0x48 :: 0x83 :: 0xf8 :: n :: _ => some (.user ⟨.bin .cmp .q (.reg .rax) (.imm (n.toBitVec.signExtend 64)), 4⟩)
  | 0x75 :: n :: _ => some (.user ⟨.jcc .ne (n.toBitVec.signExtend 64), 2⟩)
  | 0x31 :: 0xed :: _ => some (.user ⟨.bin .xor .d (.reg .rbp) (.reg .rbp), 2⟩)
  | 0x48 :: 0x89 :: 0xe8 :: _ => some (.user ⟨.mov .q (.reg .rax) (.reg .rbp), 3⟩)
  | 0x48 :: 0x83 :: 0xc4 :: n :: _ => some (.user ⟨.bin .add .q (.reg .rsp) (.imm (n.toBitVec.signExtend 64)), 4⟩)
  | 0x41 :: 0x5f :: _ => some (.user ⟨.pop .q (.reg .r15), 2⟩)
  | 0x41 :: 0x5e :: _ => some (.user ⟨.pop .q (.reg .r14), 2⟩)
  | 0x41 :: 0x5d :: _ => some (.user ⟨.pop .q (.reg .r13), 2⟩)
  | 0x41 :: 0x5c :: _ => some (.user ⟨.pop .q (.reg .r12), 2⟩)
  | 0x5d :: _ => some (.user ⟨.pop .q (.reg .rbp), 1⟩)
  | 0x5b :: _ => some (.user ⟨.pop .q (.reg .rbx), 1⟩)
  | 0xc3 :: _ => some (.user ⟨.ret, 1⟩)
  | _ => none

def instructions : List Native :=
  [.user ⟨.push .q (.reg .rbx), 1⟩, .user ⟨.push .q (.reg .rbp), 1⟩,
   .user ⟨.push .q (.reg .r12), 2⟩, .user ⟨.push .q (.reg .r13), 2⟩,
   .user ⟨.push .q (.reg .r14), 2⟩, .user ⟨.push .q (.reg .r15), 2⟩,
   .user ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩,
   .user ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩, .user ⟨.mov .d (.reg .rbp) (.imm 8), 5⟩,
   .user ⟨.call (.rel (-91)), 5⟩, .user ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩,
   .user ⟨.jcc .e 29, 2⟩, .user ⟨.mov .q (.mem {base := some .rbx}) (.reg .rax), 3⟩,
   .user ⟨.lea .q .rdi {base := some .rbx, disp := 8}, 4⟩,
   .user ⟨.mov .d (.reg .rsi) (.imm 32), 5⟩, .user ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩,
   .user ⟨.mov .d (.reg .rax) (.imm 318), 5⟩, .randomTrap,
   .user ⟨.bin .cmp .q (.reg .rax) (.imm 32), 4⟩, .user ⟨.jcc .ne 2, 2⟩,
   .user ⟨.bin .xor .d (.reg .rbp) (.reg .rbp), 2⟩,
   .user ⟨.mov .q (.reg .rax) (.reg .rbp), 3⟩, .user ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩,
   .user ⟨.pop .q (.reg .r15), 2⟩, .user ⟨.pop .q (.reg .r14), 2⟩,
   .user ⟨.pop .q (.reg .r13), 2⟩, .user ⟨.pop .q (.reg .r12), 2⟩,
   .user ⟨.pop .q (.reg .rbp), 1⟩, .user ⟨.pop .q (.reg .rbx), 1⟩, .user ⟨.ret, 1⟩]

def offsets : List Nat := [0, 1, 2, 4, 6, 8, 10, 14, 17, 22, 27, 30, 32, 35, 39, 44, 46, 51, 53, 57, 59, 61, 64, 68, 70, 72, 74, 76, 77, 78]
def lengths : List Nat := [1, 1, 2, 2, 2, 2, 4, 3, 5, 5, 3, 2, 3, 4, 5, 2, 5, 2, 4, 2, 2, 3, 4, 2, 2, 2, 2, 1, 1, 1]
abbrev Slot := Fin 30
def trapSlot : Slot := 17
def callSlot : Slot := 9
def offset (i : Slot) : Nat := offsets[i.val]!
def instruction (i : Slot) : Native := instructions[i.val]'(by exact i.isLt)
def width (i : Slot) : Nat := lengths[i.val]!
def bytesAt (i : Slot) : List UInt8 := (image.drop (offset i)).take (width i)
def pcAt (base : Val) (i : Slot) : Val := base + BitVec.ofNat 64 (offset i)

theorem image_decode : ∀ i : Slot, decode (bytesAt i) = some (instruction i) := by decide +kernel
theorem image_covered : (instructions.map Native.length).scanl Nat.add 0 = offsets ++ [image.length] := by decide +kernel
theorem slot_width : ∀ i : Slot, (instruction i).length = width i := by decide +kernel
theorem trap_only : ∀ i : Slot, instruction i = .randomTrap ↔ i = trapSlot := by decide +kernel

end Discv5.ShellClock.X86_64.Linux
