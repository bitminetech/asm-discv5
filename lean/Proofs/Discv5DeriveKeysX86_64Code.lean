import Models.Discv5DeriveKeysNativeImage
import ImportedProofs.Secp256k1Verify.X86_64.Code

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.Keccak256 (byteLength decodeSequence instructionAt)

def offsets : List Nat :=
  [0x00, 0x01, 0x02, 0x04, 0x06, 0x08, 0x0a, 0x11, 0x14, 0x17, 0x1a,
   0x1d, 0x20, 0x29, 0x31, 0x3a, 0x3d, 0x40, 0x45, 0x4a, 0x4d, 0x53,
   0x5c, 0x65, 0x6e, 0x73, 0x76, 0x7b, 0x80, 0x8c, 0x98, 0xa4, 0xb0,
   0xb5, 0xb9, 0xc1, 0xc9, 0xce, 0xda, 0xe6, 0xf2, 0xfa, 0x101, 0x106,
   0x10b, 0x10e, 0x111, 0x116, 0x11b, 0x127, 0x133, 0x13b, 0x143, 0x14a, 0x152,
   0x15a, 0x162, 0x16a, 0x172, 0x17a, 0x17f, 0x187, 0x18a, 0x192, 0x196, 0x19e,
   0x1a2, 0x1aa, 0x1ae, 0x1b0, 0x1b2, 0x1b7, 0x1be, 0x1c0, 0x1c2, 0x1c4, 0x1c6,
   0x1c7, 0x1c8]

def chunks (layout : LinkLayout) : List (Array UInt8) :=
  (offsets.zip (offsets.drop 1 ++ [extent])).map fun (start, stop) =>
    (bytes layout).toArray.extract start stop

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  if bytes = #[0x48, 0x85, 0xc0] then some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  else Discv5.Imported.Secp256k1Verify.X86_64.decodeChunk bytes

def decoded (layout : LinkLayout) :=
  decodeSequence decodeChunk Instr.len (byteLength (chunks layout)) 0 (chunks layout)

def decodeAt (layout : LinkLayout) := instructionAt (decoded layout)

def callEdges (layout : LinkLayout) : List (Nat × Int) :=
  callSites.zip [ecdhOffset layout, copyOffset, extractOffset layout, copyOffset, copyOffset,
    expandOffset layout]

def returnOffset : Nat := 0x1c8

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem chunks_equal (layout : LinkLayout) :
    (chunks layout).flatMap Array.toList = bytes layout := by
  cases layout <;> decide +kernel

theorem image_extent (layout : LinkLayout) : (bytes layout).length = extent := by
  cases layout <;> decide +kernel

theorem linked_layout (layout : LinkLayout) :
    Crypto.Poly1305.linkedLayout decodeChunk Instr.len
      Discv5.Imported.Secp256k1Verify.X86_64.flow 0 (chunks layout) (callEdges layout) returnOffset =
    true := by
  cases layout <;> decide +kernel

end Discv5.DeriveKeys.X86_64
