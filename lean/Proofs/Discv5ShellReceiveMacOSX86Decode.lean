import Proofs.Discv5ShellReceiveMacOSX86Linked

namespace Discv5.ShellReceive.MacOS.X86_64
open X86
open Discv5.ShellClock.X86_64.Windows (imm32)
open Discv5.ShellReceive.X86_64.Linux (signedByte load store lea)

private def imm16 (a b : UInt8) : Val := (b.toBitVec ++ a.toBitVec).zeroExtend 64
private def imm32u (a b c d : UInt8) : Val :=
  (d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec).zeroExtend 64
private def imm64 (a b c d e f g h : UInt8) : Val :=
  h.toBitVec ++ g.toBitVec ++ f.toBitVec ++ e.toBitVec ++ d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec

/-- Decoder extensions for the wrapper's additional x86 encodings. Register
and address-mode bits constrain each case, while relative branches and
immediates are read from the instruction bytes. -/
def decodeReceive : List UInt8 → Option Instr
  | 0x48 :: 0xb9 :: a :: b :: c :: d :: e :: f :: g :: h :: _ =>
      some ⟨.mov .q (.reg .rcx) (.imm (imm64 a b c d e f g h)), 10⟩
  | 0x48 :: 0x39 :: 0xca :: _ => some ⟨.bin .cmp .q (.reg .rdx) (.reg .rcx), 3⟩
  | 0x48 :: 0x39 :: 0xc2 :: _ => some ⟨.bin .cmp .q (.reg .rdx) (.reg .rax), 3⟩
  | 0x0f :: 0x87 :: a :: b :: c :: d :: _ => some ⟨.jcc .a (imm32 a b c d), 6⟩
  | 0x0f :: 0x86 :: a :: b :: c :: d :: _ => some ⟨.jcc .be (imm32 a b c d), 6⟩
  | 0x0f :: 0x85 :: a :: b :: c :: d :: _ => some ⟨.jcc .ne (imm32 a b c d), 6⟩
  | 0x0f :: 0x88 :: a :: b :: c :: d :: _ => some ⟨.jcc .s (imm32 a b c d), 6⟩
  | 0x78 :: a :: _ => some ⟨.jcc .s (signedByte a), 2⟩
  | 0xe9 :: a :: b :: c :: d :: _ => some ⟨.jmp (.rel (imm32 a b c d)), 5⟩
  | 0x4c :: 0x69 :: 0xfa :: a :: b :: c :: d :: _ =>
      some ⟨.imulr .q .r15 (.reg .rdx) (some (imm32 a b c d)), 7⟩
  | 0x31 :: 0xff :: _ => some ⟨.bin .xor .d (.reg .rdi) (.reg .rdi), 2⟩
  | 0x31 :: 0xf6 :: _ => some ⟨.bin .xor .d (.reg .rsi) (.reg .rsi), 2⟩
  | 0x48 :: 0x8d :: 0xb4 :: 0x24 :: a :: b :: c :: d :: _ =>
      some ⟨lea .rsi .rsp (imm32 a b c d), 8⟩
  | 0x48 :: 0x8d :: 0x0d :: a :: b :: c :: d :: _ =>
      some ⟨.lea .q .rcx {ripRel := true, disp := imm32 a b c d}, 7⟩
  | 0x48 :: 0x89 :: 0x8c :: 0x24 :: a :: b :: c :: d :: _ =>
      some ⟨store .q .rsp (imm32 a b c d) (.reg .rcx), 8⟩
  | 0x8b :: 0x8c :: 0x24 :: a :: b :: c :: d :: _ => some ⟨load .d .rcx .rsp (imm32 a b c d), 7⟩
  | 0x48 :: 0x8b :: 0x48 :: a :: _ => some ⟨load .q .rcx .rax (signedByte a), 4⟩
  | 0x48 :: 0x8d :: 0x8c :: 0x24 :: a :: b :: c :: d :: _ =>
      some ⟨lea .rcx .rsp (imm32 a b c d), 8⟩
  | 0x48 :: 0x89 :: 0x48 :: a :: _ => some ⟨store .q .rax (signedByte a) (.reg .rcx), 4⟩
  | 0x8b :: 0xbc :: 0x24 :: a :: b :: c :: d :: _ => some ⟨load .d .rdi .rsp (imm32 a b c d), 7⟩
  | 0x48 :: 0xc7 :: 0x44 :: 0x24 :: disp :: a :: b :: c :: d :: _ =>
      some ⟨store .q .rsp (signedByte disp) (.imm (imm32 a b c d)), 9⟩
  | 0x66 :: 0xc7 :: 0x44 :: 0x24 :: disp :: a :: b :: _ =>
      some ⟨store .w .rsp (signedByte disp) (.imm (imm16 a b)), 7⟩
  | 0xc7 :: 0x44 :: 0x24 :: disp :: a :: b :: c :: d :: _ =>
      some ⟨store .d .rsp (signedByte disp) (.imm (imm32u a b c d)), 8⟩
  | 0x4c :: 0x89 :: 0x7c :: 0x24 :: disp :: _ => some ⟨store .q .rsp (signedByte disp) (.reg .r15), 5⟩
  | 0x48 :: 0x8d :: 0x74 :: 0x24 :: disp :: _ => some ⟨lea .rsi .rsp (signedByte disp), 5⟩
  | 0x48 :: 0xc7 :: 0x04 :: 0x24 :: a :: b :: c :: d :: _ =>
      some ⟨store .q .rsp 0 (.imm (imm32 a b c d)), 8⟩
  | 0x4c :: 0x8b :: 0x6c :: 0x24 :: disp :: _ => some ⟨load .q .r13 .rsp (signedByte disp), 5⟩
  | 0x4d :: 0x85 :: 0xed :: _ => some ⟨.bin .test .q (.reg .r13) (.reg .r13), 3⟩
  | 0x8b :: 0x03 :: _ => some ⟨load .d .rax .rbx 0, 2⟩
  | 0xba :: a :: b :: c :: d :: _ => some ⟨.mov .d (.reg .rdx) (.imm (imm32u a b c d)), 5⟩
  | 0x44 :: 0x0f :: 0xb7 :: 0xb4 :: 0x24 :: a :: b :: c :: d :: _ =>
      some ⟨.movx .zero .d .w .r14 (.mem {base := some .rsp, disp := imm32 a b c d}), 9⟩
  | 0x48 :: 0x8b :: 0x84 :: 0x24 :: a :: b :: c :: d :: _ => some ⟨load .q .rax .rsp (imm32 a b c d), 8⟩
  | 0x48 :: 0x8b :: 0x8c :: 0x24 :: a :: b :: c :: d :: _ => some ⟨load .q .rcx .rsp (imm32 a b c d), 8⟩
  | 0x45 :: 0x85 :: 0xf6 :: _ => some ⟨.bin .test .d (.reg .r14) (.reg .r14), 3⟩
  | 0x4c :: 0x8d :: 0x44 :: 0x24 :: disp :: _ => some ⟨lea .r8 .rsp (signedByte disp), 5⟩
  | 0x48 :: 0x8d :: 0x7c :: 0x24 :: disp :: _ => some ⟨lea .rdi .rsp (signedByte disp), 5⟩
  | 0x48 :: 0xc7 :: 0x84 :: 0x24 :: a :: b :: c :: d :: e :: f :: g :: h :: _ =>
      some ⟨store .q .rsp (imm32 a b c d) (.imm (imm32 e f g h)), 12⟩
  | 0x66 :: 0x83 :: 0xbc :: 0x24 :: a :: b :: c :: d :: value :: _ =>
      some ⟨.bin .cmp .w (.mem {base := some .rsp, disp := imm32 a b c d}) (.imm (signedByte value)), 9⟩
  | 0x44 :: 0x8b :: 0xbc :: 0x24 :: a :: b :: c :: d :: _ =>
      some ⟨load .d .r15 .rsp (imm32 a b c d), 8⟩
  | 0x44 :: 0x3b :: 0xbc :: 0x24 :: a :: b :: c :: d :: _ =>
      some ⟨.bin .cmp .d (.reg .r15) (.mem {base := some .rsp, disp := imm32 a b c d}), 8⟩
  | 0x44 :: 0x0f :: 0x42 :: 0xbc :: 0x24 :: a :: b :: c :: d :: _ =>
      some ⟨.cmov .b .d .r15 (.mem {base := some .rsp, disp := imm32 a b c d}), 9⟩
  | 0x44 :: 0x89 :: 0xff :: _ => some ⟨.mov .d (.reg .rdi) (.reg .r15), 3⟩
  | 0xc1 :: 0xef :: count :: _ => some ⟨.shift .shr .d (.reg .rdi) (.imm8 count.toBitVec), 3⟩
  | 0xff :: 0xc7 :: _ => some ⟨.un .inc .d (.reg .rdi), 2⟩
  | 0x48 :: 0x89 :: 0x84 :: 0x24 :: a :: b :: c :: d :: _ =>
      some ⟨store .q .rsp (imm32 a b c d) (.reg .rax), 8⟩
  | 0x0f :: 0xab :: 0x08 :: _ => some ⟨.bit .bts .d (.mem {base := some .rax}) (.reg .rcx), 3⟩
  | 0x0f :: 0xa3 :: 0x08 :: _ => some ⟨.bit .bt .d (.mem {base := some .rax}) (.reg .rcx), 3⟩
  | 0x41 :: 0x8d :: 0x7f :: d :: _ => some ⟨.lea .d .rdi {base := some .r15, disp := signedByte d}, 4⟩
  | 0x48 :: 0x8b :: 0xb4 :: 0x24 :: a :: b :: c :: d :: _ =>
      some ⟨load .q .rsi .rsp (imm32 a b c d), 8⟩
  | 0x31 :: 0xc9 :: _ => some ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩
  | 0x45 :: 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩
  | 0x41 :: 0x0f :: 0x92 :: 0xc6 :: _ => some ⟨.setcc .b (.reg .r14), 4⟩
  | 0x48 :: 0x8d :: 0xbc :: 0x24 :: a :: b :: c :: d :: _ =>
      some ⟨lea .rdi .rsp (imm32 a b c d), 8⟩
  | 0x48 :: 0x8b :: 0x47 :: a :: _ => some ⟨load .q .rax .rdi (signedByte a), 4⟩
  | 0x8b :: 0x3f :: _ => some ⟨load .d .rdi .rdi 0, 2⟩
  | 0x57 :: _ => some ⟨.push .q (.reg .rdi), 1⟩
  | 0x48 :: 0x89 :: 0xc7 :: _ => some ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩
  | 0x5f :: _ => some ⟨.pop .q (.reg .rdi), 1⟩
  | bytes => Discv5.ShellReceive.X86_64.Linux.decodeUser bytes

set_option maxRecDepth 4096 in
theorem linked_decoded :
    linkedSites.all (fun (bytes, instr) => decide (decodeReceive bytes = some instr)) = true := by
  decide +kernel

theorem linked_decode_at {bytes : List UInt8} {instr : Instr} (site : (bytes, instr) ∈ linkedSites) :
    decodeReceive bytes = some instr :=
  of_decide_eq_true (List.all_eq_true.mp linked_decoded (bytes, instr) site)

end Discv5.ShellReceive.MacOS.X86_64
