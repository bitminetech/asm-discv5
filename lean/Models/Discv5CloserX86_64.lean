import X86.Semantics
import Models.Discv5CloserImage

namespace Discv5.Model.Closer.X86_64

open X86

def indexed (base : GPR) : Operand := .mem {base := some base, index := some .rcx}

/-- Decode the local long-mode forms, including the SIB index and signed relative displacements. -/
def decode : List UInt8 → Option Instr
  | 0x31 :: 0xc9 :: _ => some ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩
  | 0x48 :: 0x8b :: 0x04 :: 0x0f :: _ => some ⟨.mov .q (.reg .rax) (indexed .rdi), 4⟩
  | 0x4c :: 0x8b :: 0x04 :: 0x0e :: _ => some ⟨.mov .q (.reg .r8) (indexed .rsi), 4⟩
  | 0x4c :: 0x8b :: 0x0c :: 0x0a :: _ => some ⟨.mov .q (.reg .r9) (indexed .rdx), 4⟩
  | 0x4c :: 0x31 :: 0xc8 :: _ => some ⟨.bin .xor .q (.reg .rax) (.reg .r9), 3⟩
  | 0x4d :: 0x31 :: 0xc8 :: _ => some ⟨.bin .xor .q (.reg .r8) (.reg .r9), 3⟩
  | 0x48 :: 0x0f :: 0xc8 :: _ => some ⟨.bswap .q .rax, 3⟩
  | 0x49 :: 0x0f :: 0xc8 :: _ => some ⟨.bswap .q .r8, 3⟩
  | 0x4c :: 0x39 :: 0xc0 :: _ => some ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩
  | 0x75 :: displacement :: _ => some ⟨.jcc .ne (displacement.toBitVec.signExtend 64), 2⟩
  | 0x48 :: 0x83 :: 0xc1 :: imm :: _ =>
    some ⟨.bin .add .q (.reg .rcx) (.imm (imm.toBitVec.signExtend 64)), 4⟩
  | 0x48 :: 0x83 :: 0xf9 :: imm :: _ =>
    some ⟨.bin .cmp .q (.reg .rcx) (.imm (imm.toBitVec.signExtend 64)), 4⟩
  | 0x72 :: displacement :: _ => some ⟨.jcc .b (displacement.toBitVec.signExtend 64), 2⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | 0x0f :: 0x92 :: 0xc0 :: _ => some ⟨.setcc .b (.reg .rax), 3⟩
  | 0x0f :: 0xb6 :: 0xc0 :: _ => some ⟨.movx .zero .d .b .rax (.reg .rax), 3⟩
  | _ => none

def instructions : List Instr :=
  [⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩,
   ⟨.mov .q (.reg .rax) (indexed .rdi), 4⟩,
   ⟨.mov .q (.reg .r8) (indexed .rsi), 4⟩,
   ⟨.mov .q (.reg .r9) (indexed .rdx), 4⟩,
   ⟨.bin .xor .q (.reg .rax) (.reg .r9), 3⟩,
   ⟨.bin .xor .q (.reg .r8) (.reg .r9), 3⟩,
   ⟨.bswap .q .rax, 3⟩,
   ⟨.bswap .q .r8, 3⟩,
   ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩,
   ⟨.jcc .ne 13, 2⟩,
   ⟨.bin .add .q (.reg .rcx) (.imm 8), 4⟩,
   ⟨.bin .cmp .q (.reg .rcx) (.imm 32), 4⟩,
   ⟨.jcc .b (-39), 2⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.ret, 1⟩,
   ⟨.setcc .b (.reg .rax), 3⟩,
   ⟨.movx .zero .d .b .rax (.reg .rax), 3⟩,
   ⟨.ret, 1⟩]

def offsets : List Nat := [0, 2, 6, 10, 14, 17, 20, 23, 26, 29, 31, 35, 39, 41, 43, 44, 47, 50]

theorem decode_image :
    offsets.map (fun offset => decode (Image.x86_64Bytes.drop offset)) =
      instructions.map some := by
  decide +kernel

theorem offsets_cover_image :
    (instructions.map Instr.len).scanl Nat.add 0 = offsets ++ [Image.x86_64Bytes.length] := by
  decide +kernel

end Discv5.Model.Closer.X86_64
