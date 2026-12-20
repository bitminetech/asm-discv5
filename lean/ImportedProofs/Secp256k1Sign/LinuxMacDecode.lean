import Proofs.HMACSHA256.RISCV64SailAcceptedOffsets
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.IDSign.RISCV64.Linux
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.RISCV64
set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

macro "user_mac16 " routine:ident idx:num word:term:max : command =>
  `(private theorem $(Lean.mkIdent (routine.getId.appendAfter (toString idx.getNat))) (m : RegisterMachine)
        (profile : UserDecodeProfile m) : HMACImageDecodeAt $routine m $idx := by
      reseed_sail_decode16 $word in m under profile as hmacInstruction
        agrees (decodeAtBound $routine $idx (Routine.image $routine).size))

macro "user_mac32 " routine:ident idx:num word:term:max : command =>
  `(private theorem $(Lean.mkIdent (routine.getId.appendAfter (toString idx.getNat))) (m : RegisterMachine)
        (profile : UserDecodeProfile m) : HMACImageDecodeAt $routine m $idx := by
      reseed_sail_decode32 $word in m under profile as hmacInstruction
        agrees (decodeAtBound $routine $idx (Routine.image $routine).size))

end Discv5.IDSign.RISCV64.Linux
