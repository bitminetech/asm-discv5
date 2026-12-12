import ImportedProofs.Discv5SendWhoareyouRISCV64.AesUserDecode.SailAES128CTREncrypt4Decode.Part0

namespace Discv5.SendWhoareyou.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedAES128CTREncrypt4Starts : List Nat := aes128ctrencrypt4DecodeStarts0

theorem aes128ctrencrypt4DecodeStartsComplete : some (List.range Crypto.AES128CTR.RISCV64.encrypt4Instructions.length) = some checkedAES128CTREncrypt4Starts := by
  decide +kernel

theorem aes128ctrencrypt4DecodeAtStarts (s : RegisterMachine) (profile : UserDecodeProfile s)
    (off : Nat) (h : off ∈ checkedAES128CTREncrypt4Starts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.encrypt4Instructions) s off := by
  exact aes128ctrencrypt4DecodePart0 s profile off h


end Discv5.SendWhoareyou.RISCV64
