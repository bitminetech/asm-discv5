import Models.Discv5ShellReceiveX86_64LinuxImage
import Models.Discv5ShellSendX86_64Decode

namespace Discv5.ShellReceive.X86_64.Linux

open X86
open Discv5.ShellClock.X86_64.Windows (imm32)
open Discv5.ShellSend.X86_64 (memoryOperand)

def signedByte (n : UInt8) : Val := n.toBitVec.signExtend 64

def load (size : Size) (target base : GPR) (off : Val) : Op :=
  .mov size (.reg target) (memoryOperand base off)

def store (size : Size) (base : GPR) (off : Val) (source : Operand) : Op :=
  .mov size (memoryOperand base off) source

def lea (target base : GPR) (off : Val) : Op :=
  .lea .q target {base := some base, disp := off}

def decodeUser : List UInt8 → Option Instr
  | 0x48 :: 0x89 :: 0xc1 :: _ => some ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩
  | 0x48 :: 0x8b :: 0x45 :: n :: _ => some ⟨load .q .rax .rbp (signedByte n), 4⟩
  | 0x48 :: 0x29 :: 0xc8 :: _ => some ⟨.bin .sub .q (.reg .rax) (.reg .rcx), 3⟩
  | 0x31 :: 0xd2 :: _ => some ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
  | 0xb9 :: a :: b :: c :: d :: _ => some ⟨.mov .d (.reg .rcx) (.imm (imm32 a b c d)), 5⟩
  | 0x48 :: 0xf7 :: 0xf1 :: _ => some ⟨.muldiv .div .q (.reg .rcx), 3⟩
  | 0x48 :: 0x89 :: 0x84 :: 0x24 :: a :: b :: c :: d :: _ =>
    some ⟨store .q .rsp (imm32 a b c d) (.reg .rax), 8⟩
  | 0x48 :: 0x69 :: 0xd2 :: a :: b :: c :: d :: _ =>
    some ⟨.imulr .q .rdx (.reg .rdx) (some (imm32 a b c d)), 7⟩
  | 0x48 :: 0x89 :: 0x94 :: 0x24 :: a :: b :: c :: d :: _ =>
    some ⟨store .q .rsp (imm32 a b c d) (.reg .rdx), 8⟩
  | 0x48 :: 0x8b :: 0x03 :: _ => some ⟨load .q .rax .rbx 0, 3⟩
  | 0x89 :: 0x84 :: 0x24 :: a :: b :: c :: d :: _ =>
    some ⟨store .d .rsp (imm32 a b c d) (.reg .rax), 7⟩
  | 0xc7 :: 0x84 :: 0x24 :: a :: b :: c :: d :: i :: j :: k :: l :: _ =>
    some ⟨store .d .rsp (imm32 a b c d) (.imm (imm32 i j k l)), 11⟩
  | 0x48 :: 0x8d :: 0xbc :: 0x24 :: a :: b :: c :: d :: _ =>
    some ⟨lea .rdi .rsp (imm32 a b c d), 8⟩
  | 0xbe :: a :: b :: c :: d :: _ => some ⟨.mov .d (.reg .rsi) (.imm (imm32 a b c d)), 5⟩
  | 0x48 :: 0x8d :: 0x94 :: 0x24 :: a :: b :: c :: d :: _ =>
    some ⟨lea .rdx .rsp (imm32 a b c d), 8⟩
  | 0x0f :: 0x83 :: a :: b :: c :: d :: _ => some ⟨.jcc .ae (imm32 a b c d), 6⟩
  | 0x45 :: 0x31 :: 0xed :: _ => some ⟨.bin .xor .d (.reg .r13) (.reg .r13), 3⟩
  | 0x0f :: 0x84 :: a :: b :: c :: d :: _ => some ⟨.jcc .e (imm32 a b c d), 6⟩
  | 0x49 :: 0x8d :: 0x74 :: 0x24 :: n :: _ => some ⟨lea .rsi .r12 (signedByte n), 5⟩
  | 0xba :: a :: b :: c :: d :: _ => some ⟨.mov .d (.reg .rdx) (.imm (imm32 a b c d)), 5⟩
  | 0x41 :: 0xba :: a :: b :: c :: d :: _ => some ⟨.mov .d (.reg .r10) (.imm (imm32 a b c d)), 6⟩
  | 0x4c :: 0x8d :: 0x8c :: 0x24 :: a :: b :: c :: d :: _ =>
    some ⟨lea .r9 .rsp (imm32 a b c d), 8⟩
  | 0x49 :: 0x89 :: 0xc6 :: _ => some ⟨.mov .q (.reg .r14) (.reg .rax), 3⟩
  | 0x48 :: 0x89 :: 0xe7 :: _ => some ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩
  | 0x4d :: 0x89 :: 0x74 :: 0x24 :: n :: _ => some ⟨store .q .r12 (signedByte n) (.reg .r14), 5⟩
  | 0x49 :: 0x8d :: 0x46 :: n :: _ => some ⟨lea .rax .r14 (signedByte n), 4⟩
  | 0x48 :: 0x83 :: 0xe0 :: n :: _ => some ⟨.bin .and .q (.reg .rax) (.imm (signedByte n)), 4⟩
  | 0x49 :: 0x89 :: 0x04 :: 0x24 :: _ => some ⟨store .q .r12 0 (.reg .rax), 4⟩
  | 0x4b :: 0x8d :: 0x7c :: 0x34 :: n :: _ =>
    some ⟨.lea .q .rdi {base := some .r12, index := some .r14, disp := signedByte n}, 5⟩
  | 0x49 :: 0x8d :: 0x0c :: 0x04 :: _ =>
    some ⟨.lea .q .rcx {base := some .r12, index := some .rax}, 4⟩
  | 0x48 :: 0x29 :: 0xf9 :: _ => some ⟨.bin .sub .q (.reg .rcx) (.reg .rdi), 3⟩
  | 0x4d :: 0x85 :: 0xf6 :: _ => some ⟨.bin .test .q (.reg .r14) (.reg .r14), 3⟩
  | 0x48 :: 0x3b :: 0x45 :: n :: _ => some ⟨.bin .cmp .q (.reg .rax) (memoryOperand .rbp (signedByte n)), 4⟩
  | 0x45 :: 0x31 :: 0xf6 :: _ => some ⟨.bin .xor .d (.reg .r14) (.reg .r14), 3⟩
  | 0xf3 :: 0xaa :: _ => some ⟨.repstrop .rep .stos .b, 2⟩
  | bytes => Discv5.ShellSend.X86_64.decodeUser bytes

inductive Native where
  | user (instr : Instr)
  | syscall
  deriving DecidableEq

def Native.width : Native → Nat
  | .user instr => instr.len
  | .syscall => 2

def decode : List UInt8 → Option Native
  | 0x0f :: 0x05 :: _ => some .syscall
  | bytes => (decodeUser bytes).map Native.user

abbrev Slot := Fin offsets.length

def bytesAt (i : Slot) : List UInt8 := (image.drop offsets[i.val]!).take widths[i.val]!

def instruction (i : Slot) : Native := (decode (bytesAt i)).getD (.user ⟨.nop none, 1⟩)

theorem image_decode : ∀ i : Slot, decode (bytesAt i) = some (instruction i) := by decide +kernel
theorem image_width : ∀ i : Slot, (instruction i).width = widths[i.val]! := by decide +kernel
theorem image_covered : widths.scanl Nat.add 0 = offsets ++ [image.length] := by decide +kernel

end Discv5.ShellReceive.X86_64.Linux
