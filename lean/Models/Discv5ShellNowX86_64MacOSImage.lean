import X86.Semantics

namespace Discv5.ShellNow.X86_64.MacOS
open X86

def image : List UInt8 :=
  [0x48,0x83,0xec,0x08,0xbf,0x06,0,0,0,0xff,0x15,0x29,0x8c,0,0,
   0x31,0xd2,0xb9,0x40,0x42,0x0f,0,0x48,0xf7,0xf1,0x48,0x83,0xc4,0x08,0xc3]

def imm32 (a b c d : UInt8) : Val :=
  (d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec).signExtend 64

def decode : List UInt8 → Option Instr
  | 0x53 :: _ => some ⟨.push .q (.reg .rbx), 1⟩
  | 0x55 :: _ => some ⟨.push .q (.reg .rbp), 1⟩
  | 0x41 :: 0x54 :: _ => some ⟨.push .q (.reg .r12), 2⟩
  | 0x41 :: 0x55 :: _ => some ⟨.push .q (.reg .r13), 2⟩
  | 0x41 :: 0x56 :: _ => some ⟨.push .q (.reg .r14), 2⟩
  | 0x41 :: 0x57 :: _ => some ⟨.push .q (.reg .r15), 2⟩
  | 0x48 :: 0x83 :: 0xec :: n :: _ => some ⟨.bin .sub .q (.reg .rsp) (.imm (n.toBitVec.signExtend 64)), 4⟩
  | 0xbf :: a :: b :: c :: d :: _ => some ⟨.mov .d (.reg .rdi) (.imm (imm32 a b c d)), 5⟩
  | 0xff :: 0x15 :: a :: b :: c :: d :: _ =>
    some ⟨.call (.indirect (.mem {ripRel := true, disp := imm32 a b c d})), 6⟩
  | 0x31 :: 0xd2 :: _ => some ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
  | 0xb9 :: a :: b :: c :: d :: _ => some ⟨.mov .d (.reg .rcx) (.imm (imm32 a b c d)), 5⟩
  | 0x48 :: 0xf7 :: 0xf1 :: _ => some ⟨.muldiv .div .q (.reg .rcx), 3⟩
  | 0x48 :: 0x83 :: 0xc4 :: n :: _ => some ⟨.bin .add .q (.reg .rsp) (.imm (n.toBitVec.signExtend 64)), 4⟩
  | 0x41 :: 0x5f :: _ => some ⟨.pop .q (.reg .r15), 2⟩
  | 0x41 :: 0x5e :: _ => some ⟨.pop .q (.reg .r14), 2⟩
  | 0x41 :: 0x5d :: _ => some ⟨.pop .q (.reg .r13), 2⟩
  | 0x41 :: 0x5c :: _ => some ⟨.pop .q (.reg .r12), 2⟩
  | 0x5d :: _ => some ⟨.pop .q (.reg .rbp), 1⟩
  | 0x5b :: _ => some ⟨.pop .q (.reg .rbx), 1⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def offsets : List Nat := [0,4,9,15,17,22,25,29]
def lengths : List Nat := [4,5,6,2,5,3,4,1]
def instructions : List Instr :=
  [⟨.bin .sub .q (.reg .rsp) (.imm 8),4⟩, ⟨.mov .d (.reg .rdi) (.imm 6),5⟩,
   ⟨.call (.indirect (.mem {ripRel := true, disp := 35881})),6⟩,
   ⟨.bin .xor .d (.reg .rdx) (.reg .rdx),2⟩, ⟨.mov .d (.reg .rcx) (.imm 1000000),5⟩,
   ⟨.muldiv .div .q (.reg .rcx),3⟩, ⟨.bin .add .q (.reg .rsp) (.imm 8),4⟩, ⟨.ret,1⟩]

theorem decode_image : offsets.map (fun off => decode (image.drop off)) = instructions.map some := by
  decide +kernel

end Discv5.ShellNow.X86_64.MacOS
