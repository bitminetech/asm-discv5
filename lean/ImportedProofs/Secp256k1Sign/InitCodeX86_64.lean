import Models.Discv5Init
import ImportedProofs.Secp256k1Sign.WrapperX86_64

namespace Discv5.Init.X86_64
open X86
open Crypto.Keccak256 (byteLength decodeSequence instructionAt)
set_option maxHeartbeats 24000000
set_option maxRecDepth 40000

def offsets : List Nat :=
  [0,1,2,4,6,8,10,17,20,23,28,31,36,41,44,48,53,55,57,62,67,70,73,78,83,86,89,94,97,102,106,111,116,120,124,131,135,138,142,146,153,158,161,165,169,176,181,184,188,192,200,204,207,211,216,220,227,233,240,243,250,255,259,262,267,270,277,282,286,292,297,300,304,309,312,317,320,322,325,328,333,338,341,346,351,353,360,362,364,366,368,369,370]

def chunks (layout : LinkLayout) : List (Array UInt8) :=
  (offsets.zip (offsets.drop 1 ++ [extent])).map fun (start, stop) =>
    (bytes layout).toArray.extract start stop

def calls (layout : LinkLayout) : List (Nat × Int) :=
  edges.map fun edge => (site edge, targetOffset layout edge)

def decodeChunk (b : Array UInt8) : Option Instr :=
  if b = #[0x48,0x0f,0x47,0xc1] then some ⟨.cmov .a .q .rax (.reg .rcx),4⟩
  else if b = #[0x0f,0x95,0x47,0x20] then some ⟨.setcc .ne (.mem {base := some .rdi, disp := 32}),4⟩
  else if b = #[0x48,0x05,0xe8,0x03,0,0] then some ⟨.bin .add .q (.reg .rax) (.imm 1000),6⟩
  else IDSign.X86_64.decodeChunk b

def decoded (layout : LinkLayout) :=
  decodeSequence decodeChunk Instr.len (byteLength (chunks layout)) 0 (chunks layout)

def decodeAt (layout : LinkLayout) := instructionAt (decoded layout)

theorem linked (layout : LinkLayout) :
    Crypto.Poly1305.linkedLayout decodeChunk Instr.len
      Discv5.Imported.Secp256k1Verify.X86_64.flow 0 (chunks layout) (calls layout) 370 = true := by
  cases layout <;> decide +kernel

end Discv5.Init.X86_64
