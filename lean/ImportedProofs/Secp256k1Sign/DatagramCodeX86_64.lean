import Models.Discv5OnDatagramImage
import ImportedProofs.Secp256k1Sign.WrapperX86_64

namespace Discv5.OnDatagram.X86_64
open X86
open Crypto.Keccak256 (byteLength decodeSequence instructionAt)
set_option maxHeartbeats 24000000
set_option maxRecDepth 40000

def offsets : List Nat :=
  [0,1,2,4,6,8,10,14,17,20,24,28,33,38,43,45,53,61,68,72,76,84,92,96,100,104,109,112,116,120,127,132,135,137,144,152,159,167,174,177,181,183,188,190,194,196,201,203,208,212,214,216,218,220,221,222]

def chunks (layout : LinkLayout) : List (Array UInt8) :=
  (offsets.zip (offsets.drop 1 ++ [extent])).map fun (start, stop) =>
    (bytes layout).toArray.extract start stop

def calls (layout : LinkLayout) : List (Nat × Int) :=
  edges.map fun edge => (site edge, targetOffset layout edge)

def decodeChunk (b : Array UInt8) : Option Instr :=
  IDSign.X86_64.decodeChunk b

def decoded (layout : LinkLayout) :=
  decodeSequence decodeChunk Instr.len (byteLength (chunks layout)) 0 (chunks layout)

def decodeAt (layout : LinkLayout) := instructionAt (decoded layout)

theorem linked (layout : LinkLayout) :
    Crypto.Poly1305.linkedLayout decodeChunk Instr.len
      Discv5.Imported.Secp256k1Verify.X86_64.flow 0 (chunks layout) (calls layout) 222 = true := by
  cases layout <;> decide +kernel

end Discv5.OnDatagram.X86_64
