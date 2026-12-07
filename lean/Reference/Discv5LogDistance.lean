import Std
import EthLib.Networking.Discv5.Distance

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

/-- The native 256-bit representation converts to EthLib's network-order node ID. -/
def toEthLibNodeId (value : NodeId) : EthLib.Networking.Discv5.NodeId :=
  EthLib.Base.ByteOrder.toBE 32 value.toNat

/-- EthLib's logarithmic distance on the two network-order node IDs. -/
def reference (a b : NodeId) : Nat :=
  EthLib.Networking.Discv5.logDistance (toEthLibNodeId a) (toEthLibNodeId b)

end Discv5.LogDistance
