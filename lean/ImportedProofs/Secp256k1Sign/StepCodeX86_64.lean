import Models.Discv5StepImage
import ImportedProofs.Secp256k1Sign.WrapperX86_64

namespace Discv5.Step.X86_64
open X86
open Crypto.Keccak256 (byteLength decodeSequence instructionAt)
set_option maxHeartbeats 24000000
set_option maxRecDepth 40000

def offsets : List Nat :=
  [0,1,2,4,6,8,10,14,17,20,23,26,29,34,42,48,53,56,61,64,68,77,82,86,92,96,99,103,109,112,116,122,125,131,134,140,144,148,150,154,160,164,171,177,181,184,190,194,198,204,208,214,219,223,225,229,235,239,243,246,252,257,261,263,267,273,278,282,284,288,294,298,302,304,308,314,322,328,333,337,339,343,349,353,356,362,366,372,376,380,386,390,393,399,403,406,411,414,419,422,428,430,434,436,440,446,448,452,458,462,468,472,478,481,486,491,496,499,503,509,516,522,526,531,537,541,548,551,555,562,566,570,574,577,581,586,594,602,607,610,614,616,621,624,629,633,636,640,642,647,649,653,655,660,662,666,668,672,677,679,683,685,690,692,695,700,703,708,710,714,716,718,720,722,723,724]

def chunks (layout : LinkLayout) : List (Array UInt8) :=
  (offsets.zip (offsets.drop 1 ++ [extent])).map fun (start, stop) =>
    (bytes layout).toArray.extract start stop

def calls (layout : LinkLayout) : List (Nat × Int) :=
  edges.map fun edge => (site edge, targetOffset layout edge)

def decodeChunk (b : Array UInt8) : Option Instr :=
  if b = #[0x4c,0x3b,0x3c,0x24] then some ⟨.bin .cmp .q (.reg .r15) (.mem {base := some .rsp}),4⟩
  else if b = #[0xf6,0xc2,7] then some ⟨.bin .test .b (.reg .rdx) (.imm 7),3⟩
  else if b = #[0x48,0x3b,0x4c,0x24,8] then
    some ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .rsp, disp := 8}),5⟩
  else IDSign.X86_64.decodeChunk b

def decoded (layout : LinkLayout) :=
  decodeSequence decodeChunk Instr.len (byteLength (chunks layout)) 0 (chunks layout)

def decodeAt (layout : LinkLayout) := instructionAt (decoded layout)

theorem linked (layout : LinkLayout) :
    Crypto.Poly1305.linkedLayout decodeChunk Instr.len
      Discv5.Imported.Secp256k1Verify.X86_64.flow 0 (chunks layout) (calls layout) 724 = true := by
  cases layout <;> decide +kernel

end Discv5.Step.X86_64
