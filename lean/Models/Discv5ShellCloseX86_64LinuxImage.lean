import X86.Semantics

namespace Discv5.ShellClose.X86_64.Linux

open X86

def image : List UInt8 :=
  [0x48, 0x8b, 0x07, 0x48, 0x83, 0xf8, 0xff, 0x74, 0x11, 0x48, 0xc7, 0x07, 0xff,
   0xff, 0xff, 0xff, 0x48, 0x89, 0xc7, 0xb8, 3, 0, 0, 0, 0x0f, 0x05, 0x31, 0xc0, 0xc3]

inductive Native where
  | user (instruction : Instr)
  | closeTrap
  deriving DecidableEq

def Native.length : Native → Nat
  | .user insn => insn.len
  | .closeTrap => 2

def imm32 (a b c d : UInt8) : Val :=
  ((d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec).signExtend 64)

def decode : List UInt8 → Option Native
  | 0x48 :: 0x8b :: 0x07 :: _ => some (.user ⟨.mov .q (.reg .rax) (.mem {base := some .rdi}), 3⟩)
  | 0x48 :: 0x83 :: 0xf8 :: n :: _ =>
    some (.user ⟨.bin .cmp .q (.reg .rax) (.imm (n.toBitVec.signExtend 64)), 4⟩)
  | 0x74 :: n :: _ => some (.user ⟨.jcc .e (n.toBitVec.signExtend 64), 2⟩)
  | 0x48 :: 0xc7 :: 0x07 :: a :: b :: c :: d :: _ =>
    some (.user ⟨.mov .q (.mem {base := some .rdi}) (.imm (imm32 a b c d)), 7⟩)
  | 0x48 :: 0x89 :: 0xc7 :: _ => some (.user ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩)
  | 0xb8 :: a :: b :: c :: d :: _ => some (.user ⟨.mov .d (.reg .rax) (.imm (imm32 a b c d)), 5⟩)
  | 0x0f :: 0x05 :: _ => some .closeTrap
  | 0x31 :: 0xc0 :: _ => some (.user ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩)
  | 0xc3 :: _ => some (.user ⟨.ret, 1⟩)
  | _ => none

def instructions : List Native :=
  [.user ⟨.mov .q (.reg .rax) (.mem {base := some .rdi}), 3⟩,
   .user ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩,
   .user ⟨.jcc .e 17, 2⟩, .user ⟨.mov .q (.mem {base := some .rdi}) (.imm (-1)), 7⟩,
   .user ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩, .user ⟨.mov .d (.reg .rax) (.imm 3), 5⟩,
   .closeTrap, .user ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩, .user ⟨.ret, 1⟩]

def offsets : List Nat := [0, 3, 7, 9, 16, 19, 24, 26, 28]
def lengths : List Nat := [3, 4, 2, 7, 3, 5, 2, 2, 1]
abbrev Slot := Fin 9
def trapSlot : Slot := 6
def offset (i : Slot) : Nat := offsets[i.val]!
def instruction (i : Slot) : Native := instructions[i.val]'(by exact i.isLt)
def width (i : Slot) : Nat := lengths[i.val]!
def bytesAt (i : Slot) : List UInt8 := (image.drop (offset i)).take (width i)
def pcAt (base : Val) (i : Slot) : Val := base + BitVec.ofNat 64 (offset i)

end Discv5.ShellClose.X86_64.Linux
