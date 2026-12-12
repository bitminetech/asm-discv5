import ImportedProofs.Discv5MessageDecrypt.RISCV64.OpenInvocation

namespace Discv5.MessageDecrypt.RISCV64.Open

open Crypto.RISCV64 (Addr Reg)
open Crypto.AES128GCMAE.RISCV64 (wrapperOutputCapacity)

structure SamePublic {base : Addr} (a b : Invocation base) : Prop where
  registers : ∀ r ∈ ([1#5, 2#5, 10#5, 11#5, 12#5, 13#5, 14#5] : List Reg), a.cpu.reg r = b.cpu.reg r
  capacity : wrapperOutputCapacity a.cpu = wrapperOutputCapacity b.cpu
  inputCount : a.sealed.bytes.size = b.sealed.bytes.size
  inputOffset : a.sealed.offset = b.sealed.offset
  aadCount : a.associated.bytes.size = b.associated.bytes.size
  aadOffset : a.associated.offset = b.associated.offset
  tagOutcome : a.reference.1 = 0 ↔ b.reference.1 = 0

end Discv5.MessageDecrypt.RISCV64.Open
