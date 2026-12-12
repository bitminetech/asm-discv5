import X86.Semantics

namespace Discv5.ShellNow.X86_64.Windows
open X86

/-- Exact caller and import thunk in the reviewed Windows x86-64 node. -/
def image : List UInt8 :=
  [0x48, 0x83, 0xec, 0x28, 0x48, 0x8d, 0x4c, 0x24, 0x20, 0xe8, 0x32, 0x0f, 0, 0,
   0x48, 0x8b, 0x44, 0x24, 0x20, 0x31, 0xd2, 0xb9, 0x10, 0x27, 0, 0, 0x48, 0xf7, 0xf1,
   0x48, 0x83, 0xc4, 0x28, 0xc3]
def importImage : List UInt8 := [0xff, 0x25, 0xc2, 0x14, 0, 0]

def signed32 (a b c d : UInt8) : Val :=
  (d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec).signExtend 64

def outputOperand : Ea := {base := some .rsp, disp := 32}

def decode : List UInt8 → Option Instr
  | 0x48 :: 0x83 :: 0xec :: n :: _ =>
    some ⟨.bin .sub .q (.reg .rsp) (.imm (n.toBitVec.signExtend 64)), 4⟩
  | 0x48 :: 0x8d :: 0x4c :: 0x24 :: 0x20 :: _ => some ⟨.lea .q .rcx outputOperand, 5⟩
  | 0x48 :: 0x8b :: 0x44 :: 0x24 :: 0x20 :: _ => some ⟨.mov .q (.reg .rax) (.mem outputOperand), 5⟩
  | 0x31 :: 0xd2 :: _ => some ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
  | 0xb9 :: a :: b :: c :: d :: _ => some ⟨.mov .d (.reg .rcx) (.imm (signed32 a b c d)), 5⟩
  | 0x48 :: 0xf7 :: 0xf1 :: _ => some ⟨.muldiv .div .q (.reg .rcx), 3⟩
  | 0xe8 :: a :: b :: c :: d :: _ => some ⟨.call (.rel (signed32 a b c d)), 5⟩
  | 0x48 :: 0x83 :: 0xc4 :: n :: _ =>
    some ⟨.bin .add .q (.reg .rsp) (.imm (n.toBitVec.signExtend 64)), 4⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | 0xff :: 0x25 :: a :: b :: c :: d :: _ =>
    some ⟨.jmp (.indirect (.mem {ripRel := true, disp := signed32 a b c d})), 6⟩
  | _ => none

def offsets : List Nat := [0, 4, 9, 14, 19, 21, 26, 29, 33]
def lengths : List Nat := [4, 5, 5, 5, 2, 5, 3, 4, 1]
def instructions : List Instr :=
  [⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩, ⟨.lea .q .rcx outputOperand, 5⟩, ⟨.call (.rel 3890), 5⟩,
   ⟨.mov .q (.reg .rax) (.mem outputOperand), 5⟩, ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩,
   ⟨.mov .d (.reg .rcx) (.imm 10000), 5⟩, ⟨.muldiv .div .q (.reg .rcx), 3⟩,
   ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩, ⟨.ret, 1⟩]
def importInstruction : Instr :=
  ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5314})), 6⟩

theorem decode_image : offsets.map (fun off => decode (image.drop off)) = instructions.map some := by
  decide +kernel

theorem decode_import : decode importImage = some importInstruction := by decide +kernel

end Discv5.ShellNow.X86_64.Windows
