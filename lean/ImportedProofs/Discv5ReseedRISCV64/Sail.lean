import ImportedProofs.Discv5ReseedRISCV64.Decode
import Models.RISCV64LinuxRAM
import Proofs.RISCV64.ModeledBaseline

namespace Discv5.Reseed.RISCV64
open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort

example : Discv5.LoadBE.RISCV64.Machine = Crypto.RISCV64.SailPort.Machine := rfl
example : Discv5.RISCV64.LinuxRAM.RAMMachine = Crypto.RISCV64.SailPort.Machine := rfl

/-- The Linux replay consumes this path without requiring the upstream physical
RAM window or Machine privilege assumption. -/
theorem shaPath {base : Addr} {s : CPU} {message : Crypto.Reference.ByteList} {extent : Nat}
    (entry : CallerEntry base s message extent) :
    ∃ out, ImageExecution base s (callCode message.bytes.size) out ∧
      PermittedPath base s (callCode message.bytes.size) ∧ CallResult s out message ∧ FrameResult s out :=
  sha_call_path entry

end Discv5.Reseed.RISCV64
