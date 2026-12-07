import X86.Semantics
import Models.Discv5PrefixEqualImage

namespace Discv5.Model.PrefixEqual.X86_64

open X86

private def imm32 (a b c d : UInt8) : Operand :=
  .imm ((d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec).zeroExtend 64)

/-- Decode the exact long-mode operand forms fetched by the prefix comparator. -/
def decode : List UInt8 → Option Instr
  | 0x45 :: 0x31 :: 0xc9 :: _ => some ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩
  | 0x48 :: 0x83 :: 0xfa :: imm :: _ =>
    some ⟨.bin .cmp .q (.reg .rdx) (.imm (imm.toBitVec.signExtend 64)), 4⟩
  | 0x72 :: disp :: _ => some ⟨.jcc .b (disp.toBitVec.signExtend 64), 2⟩
  | 0x0f :: 0xb6 :: 0x07 :: _ => some ⟨.movx .zero .d .b .rax (.mem { base := some .rdi }), 3⟩
  | 0x44 :: 0x0f :: 0xb6 :: 0x06 :: _ =>
    some ⟨.movx .zero .d .b .r8 (.mem { base := some .rsi }), 4⟩
  | 0x44 :: 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .r8), 3⟩
  | 0x41 :: 0x09 :: 0xc1 :: _ => some ⟨.bin .or .d (.reg .r9) (.reg .rax), 3⟩
  | 0x48 :: 0xff :: 0xc7 :: _ => some ⟨.un .inc .q (.reg .rdi), 3⟩
  | 0x48 :: 0xff :: 0xc6 :: _ => some ⟨.un .inc .q (.reg .rsi), 3⟩
  | 0x48 :: 0x83 :: 0xea :: imm :: _ =>
    some ⟨.bin .sub .q (.reg .rdx) (.imm (imm.toBitVec.signExtend 64)), 4⟩
  | 0xeb :: disp :: _ => some ⟨.jmp (.rel (disp.toBitVec.signExtend 64)), 2⟩
  | 0x48 :: 0x85 :: 0xd2 :: _ => some ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩
  | 0x74 :: disp :: _ => some ⟨.jcc .e (disp.toBitVec.signExtend 64), 2⟩
  | 0xb9 :: a :: b :: c :: d :: _ => some ⟨.mov .d (.reg .rcx) (imm32 a b c d), 5⟩
  | 0x29 :: 0xd1 :: _ => some ⟨.bin .sub .d (.reg .rcx) (.reg .rdx), 2⟩
  | 0xd3 :: 0xe8 :: _ => some ⟨.shift .shr .d (.reg .rax) .cl, 2⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0x45 :: 0x85 :: 0xc9 :: _ => some ⟨.bin .test .d (.reg .r9) (.reg .r9), 3⟩
  | 0x0f :: 0x94 :: 0xc0 :: _ => some ⟨.setcc .e (.reg .rax), 3⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def instructions : List Instr :=
  [⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩,
   ⟨.bin .cmp .q (.reg .rdx) (.imm 8), 4⟩,
   ⟨.jcc .b 25, 2⟩,
   ⟨.movx .zero .d .b .rax (.mem { base := some .rdi }), 3⟩,
   ⟨.movx .zero .d .b .r8 (.mem { base := some .rsi }), 4⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .r8), 3⟩,
   ⟨.bin .or .d (.reg .r9) (.reg .rax), 3⟩,
   ⟨.un .inc .q (.reg .rdi), 3⟩,
   ⟨.un .inc .q (.reg .rsi), 3⟩,
   ⟨.bin .sub .q (.reg .rdx) (.imm 8), 4⟩,
   ⟨.jmp (.rel (-31)), 2⟩,
   ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩,
   ⟨.jcc .e 22, 2⟩,
   ⟨.movx .zero .d .b .rax (.mem { base := some .rdi }), 3⟩,
   ⟨.movx .zero .d .b .r8 (.mem { base := some .rsi }), 4⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .r8), 3⟩,
   ⟨.mov .d (.reg .rcx) (.imm 8), 5⟩,
   ⟨.bin .sub .d (.reg .rcx) (.reg .rdx), 2⟩,
   ⟨.shift .shr .d (.reg .rax) .cl, 2⟩,
   ⟨.bin .or .d (.reg .r9) (.reg .rax), 3⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.bin .test .d (.reg .r9) (.reg .r9), 3⟩,
   ⟨.setcc .e (.reg .rax), 3⟩,
   ⟨.ret, 1⟩]

def offsets : List Nat :=
  [0, 3, 7, 9, 12, 16, 19, 22, 25, 28, 32, 34, 37, 39, 42, 46, 49, 54, 56, 58, 61, 63, 66, 69]

theorem decode_image :
    offsets.map (fun offset => decode (Image.x86_64Bytes.drop offset)) =
      instructions.map some := by
  decide +kernel

theorem offsets_cover_image :
    (instructions.map Instr.len).scanl Nat.add 0 = offsets ++ [Image.x86_64Bytes.length] := by
  decide +kernel

end Discv5.Model.PrefixEqual.X86_64
