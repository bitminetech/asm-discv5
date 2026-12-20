import Models.Discv5IDSign
import ImportedProofs.Secp256k1Verify.X86_64.Code

namespace Discv5.IDSign.X86_64
open X86
open Crypto.Keccak256 (byteLength decodeSequence instructionAt)
set_option maxHeartbeats 12000000
set_option maxRecDepth 25000

def offsets : List Nat :=
  [0,1,2,4,6,8,10,17,20,23,26,29,32,35,42,47,52,55,58,63,68,71,74,79,84,
   87,90,95,100,103,108,116,118,123,126,134,137,142,146,148,153,160,162,164,166,168,169,170]

def chunks (layout : LinkLayout) : List (Array UInt8) :=
  (offsets.zip (offsets.drop 1 ++ [extent])).map fun (start, stop) =>
    (bytes layout).toArray.extract start stop

def decodeChunk (b : Array UInt8) : Option Instr :=
  if b = #[0x48, 0x83, 0xf8, 0x04] then some ⟨.bin .cmp .q (.reg .rax) (.imm 4), 4⟩
  else if b = #[0x75, 0x05] then some ⟨.jcc .ne 5, 2⟩
  else Discv5.Imported.Secp256k1Verify.X86_64.decodeChunk b

def decoded (layout : LinkLayout) :=
  decodeSequence decodeChunk Instr.len (byteLength (chunks layout)) 0 (chunks layout)

def decodeAt (layout : LinkLayout) := instructionAt (decoded layout)

def calls (layout : LinkLayout) : List (Nat × Int) :=
  [(47,-0x1300),(63,-0x1300),(79,-0x1300),(95,-0x1300),(118,-0x1110),(137,signOffset layout)]

theorem linked (layout : LinkLayout) :
    Crypto.Poly1305.linkedLayout decodeChunk Instr.len
      Discv5.Imported.Secp256k1Verify.X86_64.flow 0 (chunks layout) (calls layout) 170 = true := by
  cases layout <;> decide +kernel

end Discv5.IDSign.X86_64
