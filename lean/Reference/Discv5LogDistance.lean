import Std

namespace Discv5.LogDistance

/-- A node ID is the network-order 32-byte encoding of a 256-bit value. -/
abbrev NodeId := BitVec 256

/-- Read the network-order bitvector of a byte sequence, with the first byte most significant. -/
def networkWord : (bytes : List UInt8) → BitVec (8 * bytes.length)
  | [] => 0#0
  | byte :: bytes => (byte.toBitVec ++ networkWord bytes).setWidth (8 * (bytes.length + 1))

/-- The bit length of the first k low bits, computed by scanning from the highest indexed bit. -/
def bitLengthUpTo {w : Nat} (value : BitVec w) : Nat → Nat
  | 0 => 0
  | k + 1 => if value.getLsbD k then k + 1 else bitLengthUpTo value k

def bitLength {w : Nat} (value : BitVec w) : Nat := bitLengthUpTo value w

/-- Zero for equal IDs, otherwise 256 minus the number of leading zeros of their XOR. -/
def reference (a b : NodeId) : Nat := bitLength (a ^^^ b)

end Discv5.LogDistance
