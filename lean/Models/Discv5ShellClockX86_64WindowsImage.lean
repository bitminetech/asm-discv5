import X86.Semantics

namespace Discv5.ShellClock.X86_64.Windows
open X86

/-- Linked caller bytes, including the fixed-size valid-zero fallthrough. -/
def image : List UInt8 :=
  [0x53,0x55,0x41,0x54,0x41,0x55,0x41,0x56,0x41,0x57,0x48,0x83,0xec,0x28,
   0x48,0x89,0xfb,0xbd,0x08,0,0,0,0xe8,0xb5,0xff,0xff,0xff,
   0x90,0x90,0x90,0x90,0x90,0x48,0x89,0x03,0x31,0xc9,0x48,0x8d,0x53,0x08,
   0x41,0xb8,0x20,0,0,0,0x41,0xb9,0x02,0,0,0,0xe8,0xc6,0x0e,0,0,
   0x85,0xc0,0x75,0x02,0x31,0xed,0x48,0x89,0xe8,0x48,0x83,0xc4,0x28,
   0x41,0x5f,0x41,0x5e,0x41,0x5d,0x41,0x5c,0x5d,0x5b,0xc3]

/-- The named BCrypt import thunk in the linked executable. -/
def importImage : List UInt8 := [0xff,0x25,0x02,0x15,0,0]

def imm32 (a b c d : UInt8) : Val :=
  ((d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec).signExtend 64)

def decode : List UInt8 → Option Instr
  | 0x53 :: _ => some ⟨.push .q (.reg .rbx), 1⟩
  | 0x55 :: _ => some ⟨.push .q (.reg .rbp), 1⟩
  | 0x41 :: 0x54 :: _ => some ⟨.push .q (.reg .r12), 2⟩
  | 0x41 :: 0x55 :: _ => some ⟨.push .q (.reg .r13), 2⟩
  | 0x41 :: 0x56 :: _ => some ⟨.push .q (.reg .r14), 2⟩
  | 0x41 :: 0x57 :: _ => some ⟨.push .q (.reg .r15), 2⟩
  | 0x48 :: 0x83 :: 0xec :: n :: _ => some ⟨.bin .sub .q (.reg .rsp) (.imm (n.toBitVec.signExtend 64)), 4⟩
  | 0x48 :: 0x89 :: 0xfb :: _ => some ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩
  | 0xbd :: a :: b :: c :: d :: _ => some ⟨.mov .d (.reg .rbp) (.imm (imm32 a b c d)), 5⟩
  | 0xe8 :: a :: b :: c :: d :: _ => some ⟨.call (.rel (imm32 a b c d)), 5⟩
  | 0x90 :: _ => some ⟨.nop none, 1⟩
  | 0x48 :: 0x89 :: 0x03 :: _ => some ⟨.mov .q (.mem {base := some .rbx}) (.reg .rax), 3⟩
  | 0x31 :: 0xc9 :: _ => some ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩
  | 0x48 :: 0x8d :: 0x53 :: n :: _ => some ⟨.lea .q .rdx {base := some .rbx, disp := n.toBitVec.signExtend 64}, 4⟩
  | 0x41 :: 0xb8 :: a :: b :: c :: d :: _ => some ⟨.mov .d (.reg .r8) (.imm (imm32 a b c d)), 6⟩
  | 0x41 :: 0xb9 :: a :: b :: c :: d :: _ => some ⟨.mov .d (.reg .r9) (.imm (imm32 a b c d)), 6⟩
  | 0x85 :: 0xc0 :: _ => some ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩
  | 0x75 :: n :: _ => some ⟨.jcc .ne (n.toBitVec.signExtend 64), 2⟩
  | 0x31 :: 0xed :: _ => some ⟨.bin .xor .d (.reg .rbp) (.reg .rbp), 2⟩
  | 0x48 :: 0x89 :: 0xe8 :: _ => some ⟨.mov .q (.reg .rax) (.reg .rbp), 3⟩
  | 0x48 :: 0x83 :: 0xc4 :: n :: _ => some ⟨.bin .add .q (.reg .rsp) (.imm (n.toBitVec.signExtend 64)), 4⟩
  | 0x41 :: 0x5f :: _ => some ⟨.pop .q (.reg .r15), 2⟩
  | 0x41 :: 0x5e :: _ => some ⟨.pop .q (.reg .r14), 2⟩
  | 0x41 :: 0x5d :: _ => some ⟨.pop .q (.reg .r13), 2⟩
  | 0x41 :: 0x5c :: _ => some ⟨.pop .q (.reg .r12), 2⟩
  | 0x5d :: _ => some ⟨.pop .q (.reg .rbp), 1⟩
  | 0x5b :: _ => some ⟨.pop .q (.reg .rbx), 1⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | 0xff :: 0x25 :: a :: b :: c :: d :: _ =>
    some ⟨.jmp (.indirect (.mem {ripRel := true, disp := imm32 a b c d})), 6⟩
  | _ => none

def importInstruction : Instr :=
  ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5378})), 6⟩

theorem decode_import : decode importImage = some importInstruction := by decide +kernel

def offsets : List Nat := [0,1,2,4,6,8,10,14,17,22,27,28,29,30,31,32,35,37,41,47,53,58,60,62,64,67,71,73,75,77,79,80,81]
def widths : List Nat := [1,1,2,2,2,2,4,3,5,5,1,1,1,1,1,3,2,4,6,6,5,2,2,2,3,4,2,2,2,2,1,1,1]
abbrev Slot := Fin 33
def bytesAt (i : Slot) : List UInt8 := (image.drop offsets[i.val]!).take widths[i.val]!

def instruction (i : Slot) : Instr := (decode (bytesAt i)).getD ⟨.nop none, 1⟩

theorem image_decode : ∀ i : Slot, decode (bytesAt i) = some (instruction i) := by decide +kernel
theorem image_width : ∀ i : Slot, (decode (bytesAt i)).map Instr.len = some widths[i.val]! := by decide +kernel
theorem image_covered : widths.scanl Nat.add 0 = offsets ++ [image.length] := by decide +kernel

end Discv5.ShellClock.X86_64.Windows
