import X86.Semantics
import Models.Discv5ENRTextDecodeStrictX86Image
import Proofs.Baseline
import Models.Discv5CopyX86_64
import Reference.Discv5ENRTextEthLib

namespace Discv5.ENRTextDecode.X86_64

open X86 Discv5.Baseline

/-- Restricted decoding for the instruction forms in the linked function. -/
def decode : List UInt8 → Option Instr
  | 0x53 :: _ => some ⟨.push .q (.reg .rbx), 1⟩
  | 0x55 :: _ => some ⟨.push .q (.reg .rbp), 1⟩
  | 0x41 :: 0x54 :: _ => some ⟨.push .q (.reg .r12), 2⟩
  | 0x41 :: 0x55 :: _ => some ⟨.push .q (.reg .r13), 2⟩
  | 0x41 :: 0x56 :: _ => some ⟨.push .q (.reg .r14), 2⟩
  | 0x41 :: 0x57 :: _ => some ⟨.push .q (.reg .r15), 2⟩
  | 0x48 :: 0x83 :: 0xec :: 0x08 :: _ => some ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩
  | 0x48 :: 0x89 :: 0xf5 :: _ => some ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩
  | 0xb8 :: 0x05 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rax) (.imm 5), 5⟩
  | 0x4c :: 0x8b :: 0x67 :: 0x10 :: _ => some ⟨.mov .q (.reg .r12) (.mem {base := some .rdi, disp := 16}), 4⟩
  | 0x49 :: 0x83 :: 0xfc :: 0x04 :: _ => some ⟨.bin .cmp .q (.reg .r12) (.imm 4), 4⟩
  | 0x0f :: 0x82 :: 0x16 :: 0x01 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .b 278, 6⟩
  | 0x48 :: 0x8b :: 0x5f :: 0x08 :: _ => some ⟨.mov .q (.reg .rbx) (.mem {base := some .rdi, disp := 8}), 4⟩
  | 0x48 :: 0x01 :: 0xfb :: _ => some ⟨.bin .add .q (.reg .rbx) (.reg .rdi), 3⟩
  | 0x81 :: 0x3b :: 0x65 :: 0x6e :: 0x72 :: 0x3a :: _ => some ⟨.bin .cmp .d (.mem {base := some .rbx}) (.imm 980577893), 6⟩
  | 0x0f :: 0x85 :: 0x03 :: 0x01 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .ne 259, 6⟩
  | 0x48 :: 0x83 :: 0xc3 :: 0x04 :: _ => some ⟨.bin .add .q (.reg .rbx) (.imm 4), 4⟩
  | 0x49 :: 0x83 :: 0xec :: 0x04 :: _ => some ⟨.bin .sub .q (.reg .r12) (.imm 4), 4⟩
  | 0x4c :: 0x89 :: 0xe1 :: _ => some ⟨.mov .q (.reg .rcx) (.reg .r12), 3⟩
  | 0x48 :: 0x83 :: 0xe1 :: 0x03 :: _ => some ⟨.bin .and .q (.reg .rcx) (.imm 3), 4⟩
  | 0x48 :: 0x83 :: 0xf9 :: 0x01 :: _ => some ⟨.bin .cmp .q (.reg .rcx) (.imm 1), 4⟩
  | 0x0f :: 0x84 :: 0xea :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .e 234, 6⟩
  | 0x31 :: 0xc9 :: _ => some ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩
  | 0x4c :: 0x39 :: 0xe1 :: _ => some ⟨.bin .cmp .q (.reg .rcx) (.reg .r12), 3⟩
  | 0x73 :: 0x34 :: _ => some ⟨.jcc .ae 52, 2⟩
  | 0x0f :: 0xb6 :: 0x14 :: 0x0b :: _ => some ⟨.movx .zero .d .b .rdx (.mem {base := some .rbx, index := some .rcx, scale := .s1}), 4⟩
  | 0x48 :: 0xff :: 0xc1 :: _ => some ⟨.un .inc .q (.reg .rcx), 3⟩
  | 0x44 :: 0x8d :: 0x42 :: 0xbf :: _ => some ⟨.lea .d .r8 {base := some .rdx, disp := (-65)}, 4⟩
  | 0x41 :: 0x83 :: 0xf8 :: 0x1a :: _ => some ⟨.bin .cmp .d (.reg .r8) (.imm 26), 4⟩
  | 0x72 :: 0xea :: _ => some ⟨.jcc .b (-22), 2⟩
  | 0x44 :: 0x8d :: 0x42 :: 0x9f :: _ => some ⟨.lea .d .r8 {base := some .rdx, disp := (-97)}, 4⟩
  | 0x72 :: 0xe0 :: _ => some ⟨.jcc .b (-32), 2⟩
  | 0x44 :: 0x8d :: 0x42 :: 0xd0 :: _ => some ⟨.lea .d .r8 {base := some .rdx, disp := (-48)}, 4⟩
  | 0x41 :: 0x83 :: 0xf8 :: 0x0a :: _ => some ⟨.bin .cmp .d (.reg .r8) (.imm 10), 4⟩
  | 0x72 :: 0xd6 :: _ => some ⟨.jcc .b (-42), 2⟩
  | 0x83 :: 0xfa :: 0x2d :: _ => some ⟨.bin .cmp .d (.reg .rdx) (.imm 45), 3⟩
  | 0x74 :: 0xd1 :: _ => some ⟨.jcc .e (-47), 2⟩
  | 0x83 :: 0xfa :: 0x5f :: _ => some ⟨.bin .cmp .d (.reg .rdx) (.imm 95), 3⟩
  | 0x74 :: 0xcc :: _ => some ⟨.jcc .e (-52), 2⟩
  | 0xe9 :: 0xaf :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.jmp (.rel 175), 5⟩
  | 0x4b :: 0x8d :: 0x0c :: 0x64 :: _ => some ⟨.lea .q .rcx {base := some .r12, index := some .r12, scale := .s2}, 4⟩
  | 0x48 :: 0xc1 :: 0xe9 :: 0x02 :: _ => some ⟨.shift .shr .q (.reg .rcx) (.imm8 2), 4⟩
  | 0xb8 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
  | 0x48 :: 0x8b :: 0x55 :: 0x00 :: _ => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rbp}), 4⟩
  | 0x48 :: 0x83 :: 0xea :: 0x18 :: _ => some ⟨.bin .sub .q (.reg .rdx) (.imm 24), 4⟩
  | 0x0f :: 0x82 :: 0x94 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .b 148, 6⟩
  | 0x48 :: 0x39 :: 0xca :: _ => some ⟨.bin .cmp .q (.reg .rdx) (.reg .rcx), 3⟩
  | 0x0f :: 0x82 :: 0x8b :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .b 139, 6⟩
  | 0x4c :: 0x8d :: 0x6d :: 0x18 :: _ => some ⟨.lea .q .r13 {base := some .rbp, disp := 24}, 4⟩
  | 0x45 :: 0x31 :: 0xf6 :: _ => some ⟨.bin .xor .d (.reg .r14) (.reg .r14), 3⟩
  | 0x45 :: 0x31 :: 0xff :: _ => some ⟨.bin .xor .d (.reg .r15) (.reg .r15), 3⟩
  | 0x4d :: 0x85 :: 0xe4 :: _ => some ⟨.bin .test .q (.reg .r12) (.reg .r12), 3⟩
  | 0x74 :: 0x67 :: _ => some ⟨.jcc .e 103, 2⟩
  | 0x0f :: 0xb6 :: 0x13 :: _ => some ⟨.movx .zero .d .b .rdx (.mem {base := some .rbx}), 3⟩
  | 0x48 :: 0xff :: 0xc3 :: _ => some ⟨.un .inc .q (.reg .rbx), 3⟩
  | 0x49 :: 0xff :: 0xcc :: _ => some ⟨.un .dec .q (.reg .r12), 3⟩
  | 0x72 :: 0x2d :: _ => some ⟨.jcc .b 45, 2⟩
  | 0x45 :: 0x8d :: 0x40 :: 0x1a :: _ => some ⟨.lea .d .r8 {base := some .r8, disp := 26}, 4⟩
  | 0x72 :: 0x1f :: _ => some ⟨.jcc .b 31, 2⟩
  | 0x45 :: 0x8d :: 0x40 :: 0x34 :: _ => some ⟨.lea .d .r8 {base := some .r8, disp := 52}, 4⟩
  | 0x72 :: 0x11 :: _ => some ⟨.jcc .b 17, 2⟩
  | 0x41 :: 0xb8 :: 0x3e :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .r8) (.imm 62), 6⟩
  | 0x74 :: 0x06 :: _ => some ⟨.jcc .e 6, 2⟩
  | 0x41 :: 0xb8 :: 0x3f :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .r8) (.imm 63), 6⟩
  | 0x49 :: 0xc1 :: 0xe6 :: 0x06 :: _ => some ⟨.shift .shl .q (.reg .r14) (.imm8 6), 4⟩
  | 0x4d :: 0x09 :: 0xc6 :: _ => some ⟨.bin .or .q (.reg .r14) (.reg .r8), 3⟩
  | 0x49 :: 0x83 :: 0xc7 :: 0x06 :: _ => some ⟨.bin .add .q (.reg .r15) (.imm 6), 4⟩
  | 0x49 :: 0x83 :: 0xff :: 0x08 :: _ => some ⟨.bin .cmp .q (.reg .r15) (.imm 8), 4⟩
  | 0x72 :: 0xaa :: _ => some ⟨.jcc .b (-86), 2⟩
  | 0x49 :: 0x83 :: 0xef :: 0x08 :: _ => some ⟨.bin .sub .q (.reg .r15) (.imm 8), 4⟩
  | 0x4c :: 0x89 :: 0xf0 :: _ => some ⟨.mov .q (.reg .rax) (.reg .r14), 3⟩
  | 0x4c :: 0x89 :: 0xf9 :: _ => some ⟨.mov .q (.reg .rcx) (.reg .r15), 3⟩
  | 0x48 :: 0xd3 :: 0xe8 :: _ => some ⟨.shift .shr .q (.reg .rax) .cl, 3⟩
  | 0x41 :: 0x88 :: 0x45 :: 0x00 :: _ => some ⟨.mov .b (.mem {base := some .r13}) (.reg .rax), 4⟩
  | 0x49 :: 0xff :: 0xc5 :: _ => some ⟨.un .inc .q (.reg .r13), 3⟩
  | 0xeb :: 0x94 :: _ => some ⟨.jmp (.rel (-108)), 2⟩
  | 0x48 :: 0xc7 :: 0x45 :: 0x08 :: 0x18 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.mem {base := some .rbp, disp := 8}) (.imm 24), 8⟩
  | 0x48 :: 0x8d :: 0x45 :: 0x18 :: _ => some ⟨.lea .q .rax {base := some .rbp, disp := 24}, 4⟩
  | 0x49 :: 0x29 :: 0xc5 :: _ => some ⟨.bin .sub .q (.reg .r13) (.reg .rax), 3⟩
  | 0x4c :: 0x89 :: 0x6d :: 0x10 :: _ => some ⟨.mov .q (.mem {base := some .rbp, disp := 16}) (.reg .r13), 4⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0x48 :: 0x83 :: 0xc4 :: 0x08 :: _ => some ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩
  | 0x41 :: 0x5f :: _ => some ⟨.pop .q (.reg .r15), 2⟩
  | 0x41 :: 0x5e :: _ => some ⟨.pop .q (.reg .r14), 2⟩
  | 0x41 :: 0x5d :: _ => some ⟨.pop .q (.reg .r13), 2⟩
  | 0x41 :: 0x5c :: _ => some ⟨.pop .q (.reg .r12), 2⟩
  | 0x5d :: _ => some ⟨.pop .q (.reg .rbp), 1⟩
  | 0x5b :: _ => some ⟨.pop .q (.reg .rbx), 1⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | 0xe9 :: 0xb9 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.jmp (.rel 185), 5⟩
  | 0x90 :: _ => some ⟨.nop none, 1⟩
  | 0x41 :: 0xf7 :: 0xc4 :: 0x02 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.bin .test .d (.reg .r12) (.imm 2), 7⟩
  | 0x74 :: 0x3f :: _ => some ⟨.jcc .e 63, 2⟩
  | 0x42 :: 0x0f :: 0xb6 :: 0x54 :: 0x23 :: 0xff :: _ =>
    some ⟨.movx .zero .d .b .rdx (.mem {base := some .rbx, index := some .r12, scale := .s1, disp := -1}), 6⟩
  | 0x72 :: 0x12 :: _ => some ⟨.jcc .b 18, 2⟩
  | 0x44 :: 0x8d :: 0x42 :: 0xb9 :: _ => some ⟨.lea .d .r8 {base := some .rdx, disp := -71}, 4⟩
  | 0x83 :: 0xfa :: 0x61 :: _ => some ⟨.bin .cmp .d (.reg .rdx) (.imm 97), 3⟩
  | 0x73 :: 0x09 :: _ => some ⟨.jcc .ae 9, 2⟩
  | 0x44 :: 0x8d :: 0x42 :: 0x04 :: _ => some ⟨.lea .d .r8 {base := some .rdx, disp := 4}, 4⟩
  | 0x83 :: 0xfa :: 0x39 :: _ => some ⟨.bin .cmp .d (.reg .rdx) (.imm 57), 3⟩
  | 0x77 :: 0xc6 :: _ => some ⟨.jcc .a (-58), 2⟩
  | 0x41 :: 0xf7 :: 0xc4 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.bin .test .d (.reg .r12) (.imm 1), 7⟩
  | 0x75 :: 0x0b :: _ => some ⟨.jcc .ne 11, 2⟩
  | 0x41 :: 0xf7 :: 0xc0 :: 0x0f :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.bin .test .d (.reg .r8) (.imm 15), 7⟩
  | 0x75 :: 0xb4 :: _ => some ⟨.jcc .ne (-76), 2⟩
  | 0xeb :: 0x09 :: _ => some ⟨.jmp (.rel 9), 2⟩
  | 0x41 :: 0xf7 :: 0xc0 :: 0x03 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.bin .test .d (.reg .r8) (.imm 3), 7⟩
  | 0x75 :: 0xa9 :: _ => some ⟨.jcc .ne (-87), 2⟩
  | 0xe9 :: 0xf5 :: 0xfe :: 0xff :: 0xff :: _ => some ⟨.jmp (.rel (-267)), 5⟩
  | _ => none

def instructions : List Instr :=
  [⟨.push .q (.reg .rbx), 1⟩,
   ⟨.push .q (.reg .rbp), 1⟩,
   ⟨.push .q (.reg .r12), 2⟩,
   ⟨.push .q (.reg .r13), 2⟩,
   ⟨.push .q (.reg .r14), 2⟩,
   ⟨.push .q (.reg .r15), 2⟩,
   ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩,
   ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩,
   ⟨.mov .d (.reg .rax) (.imm 5), 5⟩,
   ⟨.mov .q (.reg .r12) (.mem {base := some .rdi, disp := 16}), 4⟩,
   ⟨.bin .cmp .q (.reg .r12) (.imm 4), 4⟩,
   ⟨.jcc .b 278, 6⟩,
   ⟨.mov .q (.reg .rbx) (.mem {base := some .rdi, disp := 8}), 4⟩,
   ⟨.bin .add .q (.reg .rbx) (.reg .rdi), 3⟩,
   ⟨.bin .cmp .d (.mem {base := some .rbx}) (.imm 980577893), 6⟩,
   ⟨.jcc .ne 259, 6⟩,
   ⟨.bin .add .q (.reg .rbx) (.imm 4), 4⟩,
   ⟨.bin .sub .q (.reg .r12) (.imm 4), 4⟩,
   ⟨.mov .q (.reg .rcx) (.reg .r12), 3⟩,
   ⟨.bin .and .q (.reg .rcx) (.imm 3), 4⟩,
   ⟨.bin .cmp .q (.reg .rcx) (.imm 1), 4⟩,
   ⟨.jcc .e 234, 6⟩,
   ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩,
   ⟨.bin .cmp .q (.reg .rcx) (.reg .r12), 3⟩,
   ⟨.jcc .ae 52, 2⟩,
   ⟨.movx .zero .d .b .rdx (.mem {base := some .rbx, index := some .rcx, scale := .s1}), 4⟩,
   ⟨.un .inc .q (.reg .rcx), 3⟩,
   ⟨.lea .d .r8 {base := some .rdx, disp := (-65)}, 4⟩,
   ⟨.bin .cmp .d (.reg .r8) (.imm 26), 4⟩,
   ⟨.jcc .b (-22), 2⟩,
   ⟨.lea .d .r8 {base := some .rdx, disp := (-97)}, 4⟩,
   ⟨.bin .cmp .d (.reg .r8) (.imm 26), 4⟩,
   ⟨.jcc .b (-32), 2⟩,
   ⟨.lea .d .r8 {base := some .rdx, disp := (-48)}, 4⟩,
   ⟨.bin .cmp .d (.reg .r8) (.imm 10), 4⟩,
   ⟨.jcc .b (-42), 2⟩,
   ⟨.bin .cmp .d (.reg .rdx) (.imm 45), 3⟩,
   ⟨.jcc .e (-47), 2⟩,
   ⟨.bin .cmp .d (.reg .rdx) (.imm 95), 3⟩,
   ⟨.jcc .e (-52), 2⟩,
   ⟨.jmp (.rel 175), 5⟩,
   ⟨.jmp (.rel 185), 5⟩,
   ⟨.nop none, 1⟩,
   ⟨.mov .d (.reg .rax) (.imm 1), 5⟩,
   ⟨.mov .q (.reg .rdx) (.mem {base := some .rbp}), 4⟩,
   ⟨.bin .sub .q (.reg .rdx) (.imm 24), 4⟩,
   ⟨.jcc .b 148, 6⟩,
   ⟨.bin .cmp .q (.reg .rdx) (.reg .rcx), 3⟩,
   ⟨.jcc .b 139, 6⟩,
   ⟨.lea .q .r13 {base := some .rbp, disp := 24}, 4⟩,
   ⟨.bin .xor .d (.reg .r14) (.reg .r14), 3⟩,
   ⟨.bin .xor .d (.reg .r15) (.reg .r15), 3⟩,
   ⟨.bin .test .q (.reg .r12) (.reg .r12), 3⟩,
   ⟨.jcc .e 103, 2⟩,
   ⟨.movx .zero .d .b .rdx (.mem {base := some .rbx}), 3⟩,
   ⟨.un .inc .q (.reg .rbx), 3⟩,
   ⟨.un .dec .q (.reg .r12), 3⟩,
   ⟨.lea .d .r8 {base := some .rdx, disp := (-65)}, 4⟩,
   ⟨.bin .cmp .d (.reg .r8) (.imm 26), 4⟩,
   ⟨.jcc .b 45, 2⟩,
   ⟨.lea .d .r8 {base := some .rdx, disp := (-97)}, 4⟩,
   ⟨.bin .cmp .d (.reg .r8) (.imm 26), 4⟩,
   ⟨.lea .d .r8 {base := some .r8, disp := 26}, 4⟩,
   ⟨.jcc .b 31, 2⟩,
   ⟨.lea .d .r8 {base := some .rdx, disp := (-48)}, 4⟩,
   ⟨.bin .cmp .d (.reg .r8) (.imm 10), 4⟩,
   ⟨.lea .d .r8 {base := some .r8, disp := 52}, 4⟩,
   ⟨.jcc .b 17, 2⟩,
   ⟨.mov .d (.reg .r8) (.imm 62), 6⟩,
   ⟨.bin .cmp .d (.reg .rdx) (.imm 45), 3⟩,
   ⟨.jcc .e 6, 2⟩,
   ⟨.mov .d (.reg .r8) (.imm 63), 6⟩,
   ⟨.shift .shl .q (.reg .r14) (.imm8 6), 4⟩,
   ⟨.bin .or .q (.reg .r14) (.reg .r8), 3⟩,
   ⟨.bin .add .q (.reg .r15) (.imm 6), 4⟩,
   ⟨.bin .cmp .q (.reg .r15) (.imm 8), 4⟩,
   ⟨.jcc .b (-86), 2⟩,
   ⟨.bin .sub .q (.reg .r15) (.imm 8), 4⟩,
   ⟨.mov .q (.reg .rax) (.reg .r14), 3⟩,
   ⟨.mov .q (.reg .rcx) (.reg .r15), 3⟩,
   ⟨.shift .shr .q (.reg .rax) .cl, 3⟩,
   ⟨.mov .b (.mem {base := some .r13}) (.reg .rax), 4⟩,
   ⟨.un .inc .q (.reg .r13), 3⟩,
   ⟨.jmp (.rel (-108)), 2⟩,
   ⟨.mov .q (.mem {base := some .rbp, disp := 8}) (.imm 24), 8⟩,
   ⟨.lea .q .rax {base := some .rbp, disp := 24}, 4⟩,
   ⟨.bin .sub .q (.reg .r13) (.reg .rax), 3⟩,
   ⟨.mov .q (.mem {base := some .rbp, disp := 16}) (.reg .r13), 4⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩,
   ⟨.pop .q (.reg .r15), 2⟩,
   ⟨.pop .q (.reg .r14), 2⟩,
   ⟨.pop .q (.reg .r13), 2⟩,
   ⟨.pop .q (.reg .r12), 2⟩,
   ⟨.pop .q (.reg .rbp), 1⟩,
   ⟨.pop .q (.reg .rbx), 1⟩,
   ⟨.ret, 1⟩,
   ⟨.bin .test .d (.reg .r12) (.imm 2), 7⟩,
   ⟨.jcc .e 63, 2⟩,
   ⟨.movx .zero .d .b .rdx (.mem {base := some .rbx, index := some .r12, scale := .s1, disp := -1}), 6⟩,
   ⟨.lea .d .r8 {base := some .rdx, disp := -65}, 4⟩,
   ⟨.bin .cmp .d (.reg .r8) (.imm 26), 4⟩,
   ⟨.jcc .b 18, 2⟩,
   ⟨.lea .d .r8 {base := some .rdx, disp := -71}, 4⟩,
   ⟨.bin .cmp .d (.reg .rdx) (.imm 97), 3⟩,
   ⟨.jcc .ae 9, 2⟩,
   ⟨.lea .d .r8 {base := some .rdx, disp := 4}, 4⟩,
   ⟨.bin .cmp .d (.reg .rdx) (.imm 57), 3⟩,
   ⟨.jcc .a (-58), 2⟩,
   ⟨.bin .test .d (.reg .r12) (.imm 1), 7⟩,
   ⟨.jcc .ne 11, 2⟩,
   ⟨.bin .test .d (.reg .r8) (.imm 15), 7⟩,
   ⟨.jcc .ne (-76), 2⟩,
   ⟨.jmp (.rel 9), 2⟩,
   ⟨.bin .test .d (.reg .r8) (.imm 3), 7⟩,
   ⟨.jcc .ne (-87), 2⟩,
   ⟨.lea .q .rcx {base := some .r12, index := some .r12, scale := .s2}, 4⟩,
   ⟨.shift .shr .q (.reg .rcx) (.imm8 2), 4⟩,
   ⟨.jmp (.rel (-267)), 5⟩]

def offsets : List Nat := [0, 1, 2, 4, 6, 8, 10, 14, 17, 22, 26, 30, 36, 40, 43, 49, 55, 59, 63, 66, 70, 74, 80, 82, 85, 87, 91, 94, 98, 102, 104, 108, 112, 114, 118, 122, 124, 127, 129, 132, 134, 139, 144, 147, 152, 156, 160, 166, 169, 175, 179, 182, 185, 188, 190, 193, 196, 199, 203, 207, 209, 213, 217, 221, 223, 227, 231, 235, 237, 243, 246, 248, 254, 258, 261, 265, 269, 271, 275, 278, 281, 284, 288, 291, 293, 301, 305, 308, 312, 314, 318, 320, 322, 324, 326, 327, 328,
    329, 336, 338, 344, 348, 352, 354, 358, 361, 363, 367, 370, 372, 379, 381, 388, 390, 392, 399,
    401, 405, 409]

def byteImage : List UInt8 := Image.strictX86Bytes

theorem decoded_image :
    offsets.map (fun offset => decode (byteImage.drop offset)) = instructions.map some := by
  decide +kernel

def memoryImage (base : Address) (memory : Mem) : List UInt8 :=
  (List.range byteImage.length).map (fun i => UInt8.ofBitVec (memory.read (base + BitVec.ofNat 64 i)))

def ImageLoaded (base : Address) (memory : Mem) : Prop := memoryImage base memory = byteImage

def fetch (base : Address) (s : Cpu) : Option Instr :=
  decode ((memoryImage base s.mem).drop ((s.rip - base).toNat))

abbrev text (s : Cpu) := s.regs.rdi
abbrev record (s : Cpu) := s.regs.rsi
abbrev textSize (s : Cpu) := s.mem.readN (text s) 8
abbrev offset (s : Cpu) := s.mem.readN (text s + 8#64) 8
abbrev count (s : Cpu) := s.mem.readN (text s + 16#64) 8
abbrev size (s : Cpu) := s.mem.readN (record s) 8
def textStart (s : Cpu) : Address := text s + offset s
abbrev readBytes := Discv5.Copy.X86_64.readBytes
def inputBytes (s : Cpu) : List (BitVec 8) := readBytes s.mem (textStart s) (count s).toNat
def result (s : Cpu) : Result := ethLibReference (inputBytes s) (size s).toNat
def textRegion (s : Cpu) : Region := ⟨text s, (textSize s).toNat⟩
def recordRegion (s : Cpu) : Region := ⟨record s, max 24 (size s).toNat⟩
def code (s : Cpu) : Region := ⟨s.rip, byteImage.length⟩

def stackFrame (s : Cpu) : Region := ⟨s.regs.rsp - 56#64, 56⟩
def returnSlot (s : Cpu) : Region := ⟨s.regs.rsp, 8⟩
def stackExtent (s : Cpu) : Region := ⟨s.regs.rsp - 56#64, 64⟩
def continuation (s : Cpu) : Address := s.mem.readN s.regs.rsp 8

def CanonicalSpan (r : Region) : Prop := ∀ a, r.Contains a → canonical a = true

/-- The core entry is SysV AMD64, including on the other two hosted targets.
The six spills use the private 56-byte frame. The caller supplies the distinct
eight-byte return slot above it. Input and output are ordinary stable user RAM. -/
structure Entry (s : Cpu) : Prop where
  live : s.ms = none
  clearDirection : s.flags.df = false
  loaded : ImageLoaded s.rip s.mem
  codeExtent : (code s).Valid
  codeCanonical : CanonicalSpan (code s)
  inputExtent : (textRegion s).Valid
  inputCanonical : CanonicalSpan (textRegion s)
  outputExtent : (recordRegion s).Valid
  outputCanonical : CanonicalSpan (recordRegion s)
  textAligned : (text s).toNat % 8 = 0
  recordAligned : (record s).toNat % 8 = 0
  layout : 24 ≤ (offset s).toNat ∧ (offset s).toNat + (count s).toNat ≤ (textSize s).toNat
  userExtent : (textSize s).toNat < 2^62
  inputSeparate : (textRegion s).Disjoint (recordRegion s)
  codeSeparate : (code s).Disjoint (recordRegion s)
  stackAligned : s.regs.rsp.toNat % 16 = 8
  stackLower : 56 ≤ s.regs.rsp.toNat
  stackUpper : s.regs.rsp.toNat + 8 < 2^64
  stackCanonical : CanonicalSpan (stackExtent s)
  stackTextSeparate : (textRegion s).Disjoint (stackExtent s)
  stackRecordSeparate : (recordRegion s).Disjoint (stackExtent s)
  stackCodeSeparate : (code s).Disjoint (stackExtent s)
  returnOutside : ¬(code s).Contains (continuation s)
  returnCanonical : canonical (continuation s) = true

structure Access where
  pc : Address
  length : Nat
  read : Option (Address × Nat)
  write : Option (Address × Nat × BitVec 64)
  deriving DecidableEq

def observe (i : Instr) (s : Cpu) : Access :=
  let atAddr (ea : Ea) := ea.addr s (s.rip + BitVec.ofNat 64 i.len)
  ⟨s.rip,i.len, (match i.op with
    | .bin .cmp width (.mem ea) _ | .mov width _ (.mem ea) => some (atAddr ea, width.bytes)
    | .movx .zero .d .b _ (.mem ea) => some (atAddr ea, 1)
    | .pop .q _ | .ret => some (s.regs.rsp, 8)
    | _ => none), match i.op with
    | .push .q (.reg r) => some (s.regs.rsp - 8#64,8,s.regs.get r)
    | .mov .b (.mem ea) (.reg r) => some (atAddr ea,1,(s.regs.get r).truncate 8 |>.zeroExtend 64)
    | .mov .q (.mem ea) (.reg r) => some (atAddr ea,8,s.regs.get r)
    | .mov .q (.mem ea) (.imm v) => some (atAddr ea,8,v)
    | _ => none⟩

def write (m : Mem) (ev : Access) : Mem :=
  match ev.write with
  | none => m
  | some (addr,n,value) => m.writeN addr value n

def protectedEnvironment (s : Cpu) : Cpu :=
  let kept := { s.regs with rax := 0, rcx := 0, rdx := 0, rbx := 0, rbp := 0, rsp := 0,
                            r8 := 0, r12 := 0, r13 := 0, r14 := 0, r15 := 0 }
  { s with rip := 0, mem := Mem.empty, regs := kept, flags := {df := s.flags.df}, oracle := .zero }

inductive Retires (base : Address) : Cpu → List Access → Cpu → Prop where
  | done (s : Cpu) : Retires base s [] s
  | next {s t final : Cpu} {tail : List Access} (i : Instr)
      (live : s.ms = none) (fetched : fetch base s = some i) (member : i ∈ instructions)
      (step : step i s = t) (frame : protectedEnvironment t = protectedEnvironment s)
      (memory : t.mem = write s.mem (observe i s))
      (rest : Retires base t tail final) : Retires base s (observe i s :: tail) final

def plain (b : Address) (off width : Nat) : Access :=
  ⟨b + BitVec.ofNat 64 off,width,none,none⟩
def reading (b : Address) (off width : Nat) (a : Address) (count : Nat) : Access :=
  ⟨b + BitVec.ofNat 64 off,width,some (a,count),none⟩
def writing (b : Address) (off width : Nat) (a : Address) (count : Nat) (value : Address) : Access :=
  ⟨b + BitVec.ofNat 64 off,width,none,some (a,count,value)⟩

end Discv5.ENRTextDecode.X86_64
