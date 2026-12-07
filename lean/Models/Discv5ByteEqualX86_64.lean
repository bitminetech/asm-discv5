import X86.Semantics
import Models.Discv5ByteEqualImage

namespace Discv5.Model.ByteEqual.X86_64

open X86

/-- Decode the long-mode forms in this leaf. This local decoder covers the listed
encodings and preserves the signed displacement on each relative branch. -/
def decode : List UInt8 → Option Instr
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0x45 :: 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩
  | 0x48 :: 0x85 :: 0xd2 :: _ => some ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩
  | 0x74 :: displacement :: _ => some ⟨.jcc .e (displacement.toBitVec.signExtend 64), 2⟩
  | 0x0f :: 0xb6 :: 0x0f :: _ =>
    some ⟨.movx .zero .d .b .rcx (.mem { base := some .rdi }), 3⟩
  | 0x32 :: 0x0e :: _ =>
    some ⟨.bin .xor .b (.reg .rcx) (.mem { base := some .rsi }), 2⟩
  | 0x49 :: 0x09 :: 0xc8 :: _ => some ⟨.bin .or .q (.reg .r8) (.reg .rcx), 3⟩
  | 0x48 :: 0xff :: 0xc7 :: _ => some ⟨.un .inc .q (.reg .rdi), 3⟩
  | 0x48 :: 0xff :: 0xc6 :: _ => some ⟨.un .inc .q (.reg .rsi), 3⟩
  | 0x48 :: 0xff :: 0xca :: _ => some ⟨.un .dec .q (.reg .rdx), 3⟩
  | 0xeb :: displacement :: _ => some ⟨.jmp (.rel (displacement.toBitVec.signExtend 64)), 2⟩
  | 0x4d :: 0x85 :: 0xc0 :: _ => some ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩
  | 0x0f :: 0x94 :: 0xc0 :: _ => some ⟨.setcc .e (.reg .rax), 3⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def instructions : List Instr :=
  [⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩,
   ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩,
   ⟨.jcc .e 19, 2⟩,
   ⟨.movx .zero .d .b .rcx (.mem { base := some .rdi }), 3⟩,
   ⟨.bin .xor .b (.reg .rcx) (.mem { base := some .rsi }), 2⟩,
   ⟨.bin .or .q (.reg .r8) (.reg .rcx), 3⟩,
   ⟨.un .inc .q (.reg .rdi), 3⟩,
   ⟨.un .inc .q (.reg .rsi), 3⟩,
   ⟨.un .dec .q (.reg .rdx), 3⟩,
   ⟨.jmp (.rel (-24)), 2⟩,
   ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩,
   ⟨.setcc .e (.reg .rax), 3⟩,
   ⟨.ret, 1⟩]

def offsets : List Nat :=
  [0, 2, 5, 8, 10, 13, 15, 18, 21, 24, 27, 29, 32, 35]

theorem decode_image :
    offsets.map (fun offset => decode (Image.x86_64Bytes.drop offset)) =
      instructions.map some := by
  decide +kernel

theorem offsets_cover_image :
    (instructions.map Instr.len).scanl Nat.add 0 = offsets ++ [Image.x86_64Bytes.length] := by
  decide +kernel

end Discv5.Model.ByteEqual.X86_64
