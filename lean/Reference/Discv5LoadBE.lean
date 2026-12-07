import EthLib.Base.ByteOrder

namespace Discv5.LoadBE

/-- EthLib's unsigned interpretation of bytes in network order. -/
def reference (bytes : List UInt8) : Nat := EthLib.Base.ByteOrder.ofBE bytes

end Discv5.LoadBE
