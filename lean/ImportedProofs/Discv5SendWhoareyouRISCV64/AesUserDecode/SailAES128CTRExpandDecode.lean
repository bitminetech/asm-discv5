import ImportedProofs.Discv5SendWhoareyouRISCV64.AesUserDecode.SailAES128CTRExpandDecode.Part0
import ImportedProofs.Discv5SendWhoareyouRISCV64.AesUserDecode.SailAES128CTRExpandDecode.Part1

namespace Discv5.SendWhoareyou.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedAES128CTRExpandStarts : List Nat := aes128ctrexpandDecodeStarts0 ++ (aes128ctrexpandDecodeStarts1)

theorem aes128ctrexpandDecodeStartsComplete : some (List.range Crypto.AES128CTR.RISCV64.expandInstructions.length) = some checkedAES128CTRExpandStarts := by
  decide +kernel

theorem aes128ctrexpandDecodeAtStarts (s : RegisterMachine) (profile : UserDecodeProfile s)
    (off : Nat) (h : off ∈ checkedAES128CTRExpandStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.expandInstructions) s off := by
  simp only [checkedAES128CTRExpandStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact aes128ctrexpandDecodePart0 s profile off h0
  · exact aes128ctrexpandDecodePart1 s profile off h1


end Discv5.SendWhoareyou.RISCV64
