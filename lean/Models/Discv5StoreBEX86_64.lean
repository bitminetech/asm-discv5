import X86.Semantics
import Models.Discv5StoreBEImage

namespace Discv5.StoreBE.X86_64

open X86

/-- Long-mode forms in this leaf. The fixed byte patterns specify the
ModRM/SIB register fields. The signed immediates and branch offsets come
from the source byte stream. -/
def decode : List UInt8 → Option Instr
  | 0x48 :: 0x8d :: 0x0c :: 0xd5 :: b0 :: b1 :: b2 :: b3 :: _ =>
    let displacement := (b3.toBitVec ++ b2.toBitVec ++ b1.toBitVec ++ b0.toBitVec).signExtend 64
    some ⟨.lea .q .rcx { index := some .rdx, scale := .s8, disp := displacement }, 8⟩
  | 0x48 :: 0x85 :: 0xc9 :: _ =>
    some ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
  | 0x74 :: displacement :: _ =>
    some ⟨.jcc .e (displacement.toBitVec.signExtend 64), 2⟩
  | 0x48 :: 0x83 :: 0xe9 :: value :: _ =>
    some ⟨.bin .sub .q (.reg .rcx) (.imm (value.toBitVec.signExtend 64)), 4⟩
  | 0x48 :: 0x89 :: 0xf0 :: _ =>
    some ⟨.mov .q (.reg .rax) (.reg .rsi), 3⟩
  | 0x48 :: 0xd3 :: 0xe8 :: _ =>
    some ⟨.shift .shr .q (.reg .rax) .cl, 3⟩
  | 0x88 :: 0x07 :: _ =>
    some ⟨.mov .b (.mem { base := some .rdi }) (.reg .rax), 2⟩
  | 0x48 :: 0xff :: 0xc7 :: _ =>
    some ⟨.un .inc .q (.reg .rdi), 3⟩
  | 0xeb :: displacement :: _ =>
    some ⟨.jmp (.rel (displacement.toBitVec.signExtend 64)), 2⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def instructions : List Instr :=
  [⟨.lea .q .rcx { index := some .rdx, scale := .s8 }, 8⟩,
   ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩,
   ⟨.jcc .e 17, 2⟩,
   ⟨.bin .sub .q (.reg .rcx) (.imm 8), 4⟩,
   ⟨.mov .q (.reg .rax) (.reg .rsi), 3⟩,
   ⟨.shift .shr .q (.reg .rax) .cl, 3⟩,
   ⟨.mov .b (.mem { base := some .rdi }) (.reg .rax), 2⟩,
   ⟨.un .inc .q (.reg .rdi), 3⟩,
   ⟨.jmp (.rel (-22)), 2⟩,
   ⟨.ret, 1⟩]

def offsets : List Nat :=
  [0, 8, 11, 13, 17, 20, 23, 25, 28, 30]

theorem image_decode :
    offsets.map (fun offset => decode (Image.x86_64.toList.drop offset)) = instructions.map some := by
  decide +kernel

end Discv5.StoreBE.X86_64
