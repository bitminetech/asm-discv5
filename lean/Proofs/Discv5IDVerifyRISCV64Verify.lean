import Proofs.Discv5IDVerifyRISCV64Call
import Proofs.Discv5IDVerifyRISCV64SupplierSerial
import Proofs.Discv5IDVerifyRISCV64SupplierNative

namespace Discv5.IDVerify.RISCV64

open Crypto.RISCV64

def verifierEntry (linked : LinkLayout) (base : Addr) (parent : CPU) : CPU :=
  Edge.verify.entryState linked base parent

end Discv5.IDVerify.RISCV64
