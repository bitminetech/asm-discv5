import Models.Discv5ShellOpenX86_64LinuxImage
import Models.Discv5ShellReceiveX86_64LinuxDecode

namespace Discv5.ShellOpen.X86_64.Linux

open X86
open Discv5.ShellClock.X86_64.Windows (imm32)
open Discv5.ShellReceive.X86_64.Linux (signedByte load store lea Native)

/-- Extension of the receive decoder for the additional argument moves
and comparisons in open. Immediate 32-bit quantities in 64-bit moves
and near branch displacements are sign extended. -/
def decode : List UInt8 → Option Native
  | 0x49 :: 0x89 :: 0x44 :: 0x24 :: n :: _ =>
    some (.user ⟨store .q .r12 (signedByte n) (.reg .rax), 5⟩)
  | 0x48 :: 0xc7 :: 0x45 :: n :: a :: b :: c :: d :: _ =>
    some (.user ⟨store .q .rbp (signedByte n) (.imm (imm32 a b c d)), 8⟩)
  | 0x49 :: 0xc7 :: 0xc5 :: a :: b :: c :: d :: _ =>
    some (.user ⟨.mov .q (.reg .r13) (.imm (imm32 a b c d)), 7⟩)
  | 0x48 :: 0x8b :: 0x43 :: n :: _ => some (.user ⟨load .q .rax .rbx (signedByte n), 4⟩)
  | 0x48 :: 0x89 :: 0x45 :: n :: _ => some (.user ⟨store .q .rbp (signedByte n) (.reg .rax), 4⟩)
  | 0x41 :: 0xbe :: a :: b :: c :: d :: _ =>
    some (.user ⟨.mov .d (.reg .r14) (.imm (imm32 a b c d)), 6⟩)
  | 0xbf :: a :: b :: c :: d :: _ => some (.user ⟨.mov .d (.reg .rdi) (.imm (imm32 a b c d)), 5⟩)
  | 0x48 :: 0x83 :: 0xf8 :: n :: _ => some (.user ⟨.bin .cmp .q (.reg .rax) (.imm (signedByte n)), 4⟩)
  | 0x0f :: 0x85 :: a :: b :: c :: d :: _ => some (.user ⟨.jcc .ne (imm32 a b c d), 6⟩)
  | 0x4c :: 0x89 :: 0xef :: _ => some (.user ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩)
  | 0x4c :: 0x8d :: 0x94 :: 0x24 :: a :: b :: c :: d :: _ =>
    some (.user ⟨lea .r10 .rsp (imm32 a b c d), 8⟩)
  | 0x48 :: 0x89 :: 0xdf :: _ => some (.user ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩)
  | 0x48 :: 0x8b :: 0x75 :: n :: _ => some (.user ⟨load .q .rsi .rbp (signedByte n), 4⟩)
  | 0x48 :: 0x89 :: 0xc2 :: _ => some (.user ⟨.mov .q (.reg .rdx) (.reg .rax), 3⟩)
  | 0x48 :: 0x89 :: 0xe6 :: _ => some (.user ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩)
  | 0x4c :: 0x89 :: 0x6d :: n :: _ => some (.user ⟨store .q .rbp (signedByte n) (.reg .r13), 4⟩)
  | 0x49 :: 0xf7 :: 0xde :: _ => some (.user ⟨.un .neg .q (.reg .r14), 3⟩)
  | bytes => Discv5.ShellReceive.X86_64.Linux.decode bytes

abbrev Slot := Fin 90

def bytesAt (i : Slot) : List UInt8 := (image.drop offsets[i.val]!).take widths[i.val]!

def instruction (i : Slot) : Native := (decode (bytesAt i)).getD (.user ⟨.nop none, 1⟩)

set_option maxHeartbeats 5000000

theorem image_decode : ∀ i : Slot, decode (bytesAt i) = some (instruction i) := by decide +kernel
theorem image_width : ∀ i : Slot, (instruction i).width = widths[i.val]! := by decide +kernel
theorem image_covered : widths.scanl Nat.add 0 = offsets ++ [image.length] := by decide +kernel

theorem syscall_sites : ∀ i : Slot, instruction i = .syscall ↔
    i = 32 ∨ i = 45 ∨ i = 56 ∨ i = 64 ∨ i = 76 := by decide +kernel

theorem children :
    instruction 51 = .user ⟨.call (.rel (-645)), 5⟩ ∧
    instruction 69 = .user ⟨.call (.rel (-578)), 5⟩ := by decide +kernel

end Discv5.ShellOpen.X86_64.Linux
