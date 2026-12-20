import Models.Discv5IDVerifyNativeImage
import ImportedProofs.Secp256k1Verify.X86_64.Code

namespace Discv5.IDVerify.X86_64

open X86
open Crypto.Keccak256 (byteLength decodeSequence instructionAt)

def offsets : List Nat :=
  [0x00, 0x01, 0x02, 0x04, 0x06, 0x08, 0x0a, 0x11, 0x14, 0x17, 0x1a, 0x21,
   0x24, 0x27, 0x2a, 0x31, 0x36, 0x3b, 0x3e, 0x41, 0x46, 0x4b, 0x4e, 0x51,
   0x56, 0x5b, 0x5e, 0x61, 0x66, 0x6b, 0x6e, 0x73, 0x7b, 0x7d, 0x82, 0x85,
   0x8d, 0x91, 0x94, 0x99, 0x9c, 0x9e, 0xa3, 0xaa, 0xac, 0xae, 0xb0, 0xb2,
   0xb3, 0xb4]

def extent : Nat := 181

def chunks (layout : LinkLayout) : List (Array UInt8) :=
  (offsets.zip (offsets.drop 1 ++ [extent])).map fun (start, stop) =>
    (bytes layout).toArray.extract start stop

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  if bytes = #[0x48, 0x85, 0xc0] then some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  else if bytes = #[0x74, 0x05] then some ⟨.jcc .e 5, 2⟩
  else Discv5.Imported.Secp256k1Verify.X86_64.decodeChunk bytes

def decoded (layout : LinkLayout) :=
  decodeSequence decodeChunk Instr.len (byteLength (chunks layout)) 0 (chunks layout)

def decodeAt (layout : LinkLayout) := instructionAt (decoded layout)

def verifyOffset : LinkLayout → Int
  | .linuxNode => 0x7100
  | .unixRunner => 0x6bc0
  | .macosNode => 0x7330
  | .windows => -0x32d0

def callEdges (layout : LinkLayout) : List (Nat × Int) :=
  [(0x36, -0x13b0), (0x46, -0x13b0), (0x56, -0x13b0), (0x66, -0x13b0),
   (0x7d, -0x11c0), (0x94, verifyOffset layout)]

def returnOffset : Nat := 0xb4

theorem image_extent (layout : LinkLayout) : (bytes layout).length = extent := by
  cases layout <;> decide +kernel

theorem linked_layout (layout : LinkLayout) :
    Crypto.Poly1305.linkedLayout decodeChunk Instr.len
      Discv5.Imported.Secp256k1Verify.X86_64.flow 0 (chunks layout) (callEdges layout) returnOffset =
    true := by
  cases layout <;> decide +kernel

end Discv5.IDVerify.X86_64
