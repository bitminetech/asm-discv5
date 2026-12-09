import X86.Semantics

namespace Discv5.ShellNow.X86_64.Linux

open X86

def image : List UInt8 :=
  [0x48, 0x83, 0xec, 0x18, 0xbf, 1, 0, 0, 0, 0x48, 0x89, 0xe6, 0xb8, 0xe4, 0, 0, 0,
   0x0f, 0x05, 0x48, 0x89, 0xc1, 0x31, 0xc0, 0x48, 0x85, 0xc9, 0x75, 0x1b,
   0x48, 0x69, 0x0c, 0x24, 0xe8, 3, 0, 0, 0x48, 0x8b, 0x44, 0x24, 8, 0x31, 0xd2,
   0x41, 0xb8, 0x40, 0x42, 0x0f, 0, 0x49, 0xf7, 0xf0, 0x48, 0x01, 0xc8,
   0x48, 0x83, 0xc4, 0x18, 0xc3]

inductive Native where
  | user (instruction : Instr)
  | clockTrap
  deriving DecidableEq

def Native.length : Native → Nat
  | .user insn => insn.len
  | .clockTrap => 2

def imm32 (a b c d : UInt8) : Val :=
  ((d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec).signExtend 64)

def decode : List UInt8 → Option Native
  | 0x48 :: 0x83 :: 0xec :: n :: _ =>
    some (.user ⟨.bin .sub .q (.reg .rsp) (.imm (n.toBitVec.signExtend 64)), 4⟩)
  | 0xbf :: a :: b :: c :: d :: _ => some (.user ⟨.mov .d (.reg .rdi) (.imm (imm32 a b c d)), 5⟩)
  | 0x48 :: 0x89 :: 0xe6 :: _ => some (.user ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩)
  | 0xb8 :: a :: b :: c :: d :: _ => some (.user ⟨.mov .d (.reg .rax) (.imm (imm32 a b c d)), 5⟩)
  | 0x0f :: 0x05 :: _ => some .clockTrap
  | 0x48 :: 0x89 :: 0xc1 :: _ => some (.user ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩)
  | 0x31 :: 0xc0 :: _ => some (.user ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩)
  | 0x48 :: 0x85 :: 0xc9 :: _ => some (.user ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩)
  | 0x75 :: n :: _ => some (.user ⟨.jcc .ne (n.toBitVec.signExtend 64), 2⟩)
  | 0x48 :: 0x69 :: 0x0c :: 0x24 :: a :: b :: c :: d :: _ =>
    some (.user ⟨.imulr .q .rcx (.mem {base := some .rsp}) (some (imm32 a b c d)), 8⟩)
  | 0x48 :: 0x8b :: 0x44 :: 0x24 :: n :: _ =>
    some (.user ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := n.toBitVec.signExtend 64}), 5⟩)
  | 0x31 :: 0xd2 :: _ => some (.user ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩)
  | 0x41 :: 0xb8 :: a :: b :: c :: d :: _ => some (.user ⟨.mov .d (.reg .r8) (.imm (imm32 a b c d)), 6⟩)
  | 0x49 :: 0xf7 :: 0xf0 :: _ => some (.user ⟨.muldiv .div .q (.reg .r8), 3⟩)
  | 0x48 :: 0x01 :: 0xc8 :: _ => some (.user ⟨.bin .add .q (.reg .rax) (.reg .rcx), 3⟩)
  | 0x48 :: 0x83 :: 0xc4 :: n :: _ =>
    some (.user ⟨.bin .add .q (.reg .rsp) (.imm (n.toBitVec.signExtend 64)), 4⟩)
  | 0xc3 :: _ => some (.user ⟨.ret, 1⟩)
  | _ => none

def instructions : List Native :=
  [.user ⟨.bin .sub .q (.reg .rsp) (.imm 24), 4⟩,
   .user ⟨.mov .d (.reg .rdi) (.imm 1), 5⟩,
   .user ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩,
   .user ⟨.mov .d (.reg .rax) (.imm 228), 5⟩,
   .clockTrap,
   .user ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩,
   .user ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   .user ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩,
   .user ⟨.jcc .ne 27, 2⟩,
   .user ⟨.imulr .q .rcx (.mem {base := some .rsp}) (some 1000), 8⟩,
   .user ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩,
   .user ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩,
   .user ⟨.mov .d (.reg .r8) (.imm 1000000), 6⟩,
   .user ⟨.muldiv .div .q (.reg .r8), 3⟩,
   .user ⟨.bin .add .q (.reg .rax) (.reg .rcx), 3⟩,
   .user ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩,
   .user ⟨.ret, 1⟩]

def offsets : List Nat := [0, 4, 9, 12, 17, 19, 22, 24, 27, 29, 37, 42, 44, 50, 53, 56, 60]
def lengths : List Nat := [4, 5, 3, 5, 2, 3, 2, 3, 2, 8, 5, 2, 6, 3, 3, 4, 1]
abbrev Slot := Fin 17
def trapSlot : Slot := 4
def offset (i : Slot) : Nat := offsets[i.val]!
def instruction (i : Slot) : Native := instructions[i.val]'(by exact i.isLt)
def width (i : Slot) : Nat := lengths[i.val]!
def bytesAt (i : Slot) : List UInt8 := (image.drop (offset i)).take (width i)
def pcAt (base : Val) (i : Slot) : Val := base + BitVec.ofNat 64 (offset i)

end Discv5.ShellNow.X86_64.Linux
