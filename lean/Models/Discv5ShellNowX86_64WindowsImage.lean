import X86.Semantics

namespace Discv5.ShellNow.X86_64.Windows
open X86

/-- Exact caller and import thunk in the reviewed Windows x86-64 node. -/
def image : List UInt8 :=
  [0x48, 0x83, 0xec, 0x28, 0xe8, 0xf7, 0x0e, 0, 0, 0x48, 0x83, 0xc4, 0x28, 0xc3]
def importImage : List UInt8 := [0xff, 0x25, 0xb2, 0x14, 0, 0]

def signed32 (a b c d : UInt8) : Val :=
  (d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec).signExtend 64

def decode : List UInt8 → Option Instr
  | 0x48 :: 0x83 :: 0xec :: n :: _ =>
    some ⟨.bin .sub .q (.reg .rsp) (.imm (n.toBitVec.signExtend 64)), 4⟩
  | 0xe8 :: a :: b :: c :: d :: _ => some ⟨.call (.rel (signed32 a b c d)), 5⟩
  | 0x48 :: 0x83 :: 0xc4 :: n :: _ =>
    some ⟨.bin .add .q (.reg .rsp) (.imm (n.toBitVec.signExtend 64)), 4⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | 0xff :: 0x25 :: a :: b :: c :: d :: _ =>
    some ⟨.jmp (.indirect (.mem {ripRel := true, disp := signed32 a b c d})), 6⟩
  | _ => none

def offsets : List Nat := [0, 4, 9, 13]
def lengths : List Nat := [4, 5, 4, 1]
def instructions : List Instr :=
  [⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩, ⟨.call (.rel 3831), 5⟩,
   ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩, ⟨.ret, 1⟩]
def importInstruction : Instr :=
  ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5298})), 6⟩

theorem decode_image : offsets.map (fun off => decode (image.drop off)) = instructions.map some := by
  decide +kernel

theorem decode_import : decode importImage = some importInstruction := by decide +kernel

end Discv5.ShellNow.X86_64.Windows
