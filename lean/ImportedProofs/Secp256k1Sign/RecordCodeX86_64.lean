import Models.Discv5RecordBuild
import ImportedProofs.Secp256k1Sign.WrapperX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.Keccak256 (byteLength decodeSequence instructionAt)
set_option maxHeartbeats 24000000
set_option maxRecDepth 40000

def offsets : List Nat :=
  [0,1,2,4,6,8,10,17,20,23,27,32,35,42,44,48,56,59,63,68,73,76,80,85,90,93,95,98,101,106,
   113,119,127,130,135,140,143,147,150,155,163,166,169,177,182,187,190,198,206,211,214,216,
   218,220,222,230,233,237,242,247,250,258,263,268,271,275,278,283,286,289,294,301,303,310,
   317,320,325,327,334,336,338,340,342,343,344]

def chunks (layout : LinkLayout) : List (Array UInt8) :=
  (offsets.zip (offsets.drop 1 ++ [extent])).map fun (start, stop) =>
    (bytes layout).toArray.extract start stop

def calls (layout : LinkLayout) : List (Nat × Int) :=
  edges.map fun edge => (site edge, targetOffset layout edge)

def decodeChunk (b : Array UInt8) : Option Instr :=
  if b = #[0x4c,0x3b,0xa3,0xf0,0x01,0,0] then
    some ⟨.bin .cmp .q (.reg .r12) (.mem {base := some .rbx, disp := 496}),7⟩
  else IDSign.X86_64.decodeChunk b

def decoded (layout : LinkLayout) :=
  decodeSequence decodeChunk Instr.len (byteLength (chunks layout)) 0 (chunks layout)

def decodeAt (layout : LinkLayout) := instructionAt (decoded layout)

theorem linked (layout : LinkLayout) :
    Crypto.Poly1305.linkedLayout decodeChunk Instr.len
      Discv5.Imported.Secp256k1Verify.X86_64.flow 0 (chunks layout) (calls layout) 344 = true := by
  cases layout <;> decide +kernel

end Discv5.RecordBuild.X86_64
