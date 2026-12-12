import ImportedProofs.Discv5SendWhoareyouRISCV64.AesUserDecode.SailAES128CTRCtrDecode.Part0

namespace Discv5.SendWhoareyou.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedAES128CTRCtrStarts : List Nat := aes128ctrctrDecodeStarts0

theorem aes128ctrctrDecodeStartsComplete : some (List.range Crypto.AES128CTR.RISCV64.ctrInstructions.length) = some checkedAES128CTRCtrStarts := by
  decide +kernel

theorem aes128ctrctrDecodeAtStarts (s : RegisterMachine) (profile : UserDecodeProfile s)
    (off : Nat) (h : off ∈ checkedAES128CTRCtrStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.ctrInstructions) s off := by
  exact aes128ctrctrDecodePart0 s profile off h


end Discv5.SendWhoareyou.RISCV64
