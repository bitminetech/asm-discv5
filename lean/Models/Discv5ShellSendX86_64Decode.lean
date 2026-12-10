import Models.Discv5ShellSendX86_64Image
import Models.Discv5ShellClockX86_64WindowsImage
import Models.Discv5ShellSockaddrX86_64Image

namespace Discv5.ShellSend.X86_64

open X86
open Discv5.ShellSockaddr.X86_64 (Profile)
open Discv5.ShellClock.X86_64.Windows (imm32)

def archiveImage : Profile → List UInt8
  | .linux => linuxImage
  | .macos => macosImage
  | .windows => windowsImage

def offsets : Profile → List Nat
  | .linux => linuxOffsets
  | .macos => macosOffsets
  | .windows => windowsOffsets

abbrev Slot (p : Profile) := Fin (offsets p).length

def width {p : Profile} (i : Slot p) : Nat :=
  ((offsets p)[i.val + 1]?.getD (archiveImage p).length) - (offsets p)[i.val]!

def bytesAt {p : Profile} (i : Slot p) : List UInt8 :=
  ((archiveImage p).drop (offsets p)[i.val]!).take (width i)

inductive Native where
  | user (instr : Instr)
  | sendTrap
  deriving DecidableEq

def Native.width : Native → Nat
  | .user instr => instr.len
  | .sendTrap => 2

private def disp8 (b : UInt8) : Val := b.toBitVec.signExtend 64

def memoryOperand (base : GPR) (off : Val) : Operand :=
  .mem { base := some base, disp := off }

def leaOp (dst base : GPR) (off : UInt8) : Op :=
  .lea .q dst { base := some base, disp := disp8 off }

def decodeUser : List UInt8 → Option Instr
  | 0x48 :: 0x81 :: 0xec :: a :: b :: c :: d :: _ =>
    some ⟨.bin .sub .q (.reg .rsp) (.imm (imm32 a b c d)), 7⟩
  | 0x48 :: 0x81 :: 0xc4 :: a :: b :: c :: d :: _ =>
    some ⟨.bin .add .q (.reg .rsp) (.imm (imm32 a b c d)), 7⟩
  | 0x48 :: 0x89 :: 0xf5 :: _ => some ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩
  | 0x49 :: 0x89 :: 0xd4 :: _ => some ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩
  | 0x49 :: 0xc7 :: 0x04 :: 0x24 :: a :: b :: c :: d :: _ =>
    some ⟨.mov .q (memoryOperand .r12 0) (.imm (imm32 a b c d)), 8⟩
  | 0x49 :: 0xc7 :: 0x44 :: 0x24 :: n :: a :: b :: c :: d :: _ =>
    some ⟨.mov .q (memoryOperand .r12 (disp8 n)) (.imm (imm32 a b c d)), 9⟩
  | 0x41 :: 0xbd :: a :: b :: c :: d :: _ =>
    some ⟨.mov .d (.reg .r13) (.imm (imm32 a b c d)), 6⟩
  | 0x48 :: 0x83 :: 0x7d :: n :: c :: _ =>
    some ⟨.bin .cmp .q (memoryOperand .rbp (disp8 n)) (.imm (disp8 c)), 5⟩
  | 0x48 :: 0x8d :: 0x7d :: n :: _ => some ⟨leaOp .rdi .rbp n, 4⟩
  | 0x48 :: 0x8d :: 0x75 :: n :: _ => some ⟨leaOp .rsi .rbp n, 4⟩
  | 0x48 :: 0x8d :: 0x55 :: n :: _ => some ⟨leaOp .rdx .rbp n, 4⟩
  | 0x48 :: 0x8b :: 0x73 :: n :: _ => some ⟨.mov .q (.reg .rsi) (memoryOperand .rbx (disp8 n)), 4⟩
  | 0x48 :: 0x89 :: 0xe2 :: _ => some ⟨.mov .q (.reg .rdx) (.reg .rsp), 3⟩
  | 0x48 :: 0x8d :: 0x54 :: 0x24 :: n :: _ => some ⟨leaOp .rdx .rsp n, 5⟩
  | 0x48 :: 0x8d :: 0x4c :: 0x24 :: n :: _ => some ⟨leaOp .rcx .rsp n, 5⟩
  | 0x48 :: 0x85 :: 0xc0 :: _ => some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | 0x74 :: n :: _ => some ⟨.jcc .e (disp8 n), 2⟩
  | 0x49 :: 0x89 :: 0xc1 :: _ => some ⟨.mov .q (.reg .r9) (.reg .rax), 3⟩
  | 0x41 :: 0x89 :: 0xc1 :: _ => some ⟨.mov .d (.reg .r9) (.reg .rax), 3⟩
  | 0x48 :: 0x8b :: 0x3b :: _ => some ⟨.mov .q (.reg .rdi) (memoryOperand .rbx 0), 3⟩
  | 0x48 :: 0x8b :: 0x0b :: _ => some ⟨.mov .q (.reg .rcx) (memoryOperand .rbx 0), 3⟩
  | 0x48 :: 0x8b :: 0x55 :: n :: _ => some ⟨.mov .q (.reg .rdx) (memoryOperand .rbp (disp8 n)), 4⟩
  | 0x44 :: 0x8b :: 0x45 :: n :: _ => some ⟨.mov .d (.reg .r8) (memoryOperand .rbp (disp8 n)), 4⟩
  | 0x45 :: 0x31 :: 0xd2 :: _ => some ⟨.bin .xor .d (.reg .r10) (.reg .r10), 3⟩
  | 0x45 :: 0x31 :: 0xc9 :: _ => some ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩
  | 0x49 :: 0x89 :: 0xe0 :: _ => some ⟨.mov .q (.reg .r8) (.reg .rsp), 3⟩
  | 0xb8 :: a :: b :: c :: d :: _ => some ⟨.mov .d (.reg .rax) (.imm (imm32 a b c d)), 5⟩
  | 0x48 :: 0x3d :: a :: b :: c :: d :: _ =>
    some ⟨.bin .cmp .q (.reg .rax) (.imm (imm32 a b c d)), 6⟩
  | 0x83 :: 0xf8 :: n :: _ => some ⟨.bin .cmp .d (.reg .rax) (.imm (disp8 n)), 3⟩
  | 0x73 :: n :: _ => some ⟨.jcc .ae (disp8 n), 2⟩
  | 0x79 :: n :: _ => some ⟨.jcc .ns (disp8 n), 2⟩
  | 0xeb :: n :: _ => some ⟨.jmp (.rel (disp8 n)), 2⟩
  | 0x49 :: 0x89 :: 0xc5 :: _ => some ⟨.mov .q (.reg .r13) (.reg .rax), 3⟩
  | 0x41 :: 0x89 :: 0xc5 :: _ => some ⟨.mov .d (.reg .r13) (.reg .rax), 3⟩
  | 0x49 :: 0xf7 :: 0xdd :: _ => some ⟨.un .neg .q (.reg .r13), 3⟩
  | 0x44 :: 0x8b :: 0x28 :: _ => some ⟨.mov .d (.reg .r13) (memoryOperand .rax 0), 3⟩
  | 0x48 :: 0x89 :: 0x44 :: 0x24 :: n :: _ => some ⟨.mov .q (memoryOperand .rsp (disp8 n)) (.reg .rax), 5⟩
  | 0x48 :: 0x89 :: 0x4c :: 0x24 :: n :: _ => some ⟨.mov .q (memoryOperand .rsp (disp8 n)) (.reg .rcx), 5⟩
  | 0x4d :: 0x89 :: 0x6c :: 0x24 :: n :: _ => some ⟨.mov .q (memoryOperand .r12 (disp8 n)) (.reg .r13), 5⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | bytes => Discv5.ShellClock.X86_64.Windows.decode bytes

def decode : List UInt8 → Option Native
  | 0x0f :: 0x05 :: _ => some .sendTrap
  | bytes => (decodeUser bytes).map Native.user

def archiveInstruction {p : Profile} (i : Slot p) : Native :=
  (decode (bytesAt i)).getD (.user ⟨.nop none, 1⟩)

theorem archive_decode (p : Profile) (i : Slot p) :
    decode (bytesAt i) = some (archiveInstruction i) := by
  cases p <;> revert i <;> decide +kernel

theorem archive_width (p : Profile) (i : Slot p) :
    (archiveInstruction i).width = width i := by
  cases p <;> revert i <;> decide +kernel

def allocatedBytes : Profile → Nat
  | .windows => 184
  | .linux | .macos => 136

def ownStack (p : Profile) : Nat := 8 + 6 * 8 + allocatedBytes p

def linkedStack (p : Profile) : Nat := ownStack p + 8

theorem archive_stack_allocation (p : Profile) :
    decode (archiveImage p |>.drop 10) =
      some (.user ⟨.bin .sub .q (.reg .rsp) (.imm (BitVec.ofNat 64 (allocatedBytes p))), 7⟩) := by
  cases p <;> decide +kernel

theorem windows_stack : ownStack .windows = 240 ∧ linkedStack .windows = 248 := by
  decide +kernel

end Discv5.ShellSend.X86_64
