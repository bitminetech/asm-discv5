import Models.Discv5OnWhoareyouImage
import ImportedProofs.Secp256k1Sign.WrapperX86_64

namespace Discv5.OnWhoareyou.X86_64
open X86
open Crypto.Keccak256 (byteLength decodeSequence instructionAt)
set_option maxHeartbeats 24000000
set_option maxRecDepth 40000

def offsets : List Nat :=
  [0,1,2,4,6,8,10,14,17,24,29,32,38,41,45,51,55,62,65,72,77,82,89,96,101,104,110,117,121,126,131,134,137,142,147,154,158,161,168,175,180,183,189,196,199,202,209,212,217,222,225,231,239,246,251,256,259,262,266,273,277,282,285,293,302,305,309,314,319,324,328,333,338,343,348,353,358,361,366,371,376,384,392,399,407,414,418,420,427,435,443,450,455,458,461,466,473,481,488,496,499,502,506,513,520,525,528,530,533,537,542,546,551,556,561,565,569,575,582,585,588,593,597,599,601,603,605,606,607]

def chunks (layout : LinkLayout) : List (Array UInt8) :=
  (offsets.zip (offsets.drop 1 ++ [extent])).map fun (start, stop) =>
    (bytes layout).toArray.extract start stop

def calls (layout : LinkLayout) : List (Nat × Int) :=
  edges.map fun edge => (site edge, targetOffset layout edge)

def decodeChunk (b : Array UInt8) : Option Instr :=
  if b = #[0x80,0x7b,0x7c,1] then some ⟨.bin .cmp .b (.mem {base := some .rbx, disp := 124}) (.imm 1),4⟩
  else if b = #[0x48,0x3b,0x45,0x68] then some ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rbp, disp := 104}),4⟩
  else if b = #[0x48,0x05,0xe8,0x03,0,0] then some ⟨.bin .add .q (.reg .rax) (.imm 1000),6⟩
  else IDSign.X86_64.decodeChunk b

def wrapperDecoded (layout : LinkLayout) :=
  decodeSequence decodeChunk Instr.len (byteLength (chunks layout)) 0 (chunks layout)

def decodeAt (layout : LinkLayout) := instructionAt (wrapperDecoded layout)

theorem linked (layout : LinkLayout) :
    Crypto.Poly1305.linkedLayout decodeChunk Instr.len
      Discv5.Imported.Secp256k1Verify.X86_64.flow 0 (chunks layout) (calls layout) 607 = true := by
  cases layout <;> decide +kernel

end Discv5.OnWhoareyou.X86_64
