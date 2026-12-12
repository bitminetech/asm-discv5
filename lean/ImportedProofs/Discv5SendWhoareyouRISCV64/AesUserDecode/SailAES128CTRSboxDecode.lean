import ImportedProofs.Discv5SendWhoareyouRISCV64.AesUserDecode.SailAES128CTRSboxDecode.Part0
import ImportedProofs.Discv5SendWhoareyouRISCV64.AesUserDecode.SailAES128CTRSboxDecode.Part1
import ImportedProofs.Discv5SendWhoareyouRISCV64.AesUserDecode.SailAES128CTRSboxDecode.Part2
import ImportedProofs.Discv5SendWhoareyouRISCV64.AesUserDecode.SailAES128CTRSboxDecode.Part3
import ImportedProofs.Discv5SendWhoareyouRISCV64.AesUserDecode.SailAES128CTRSboxDecode.Part4
import ImportedProofs.Discv5SendWhoareyouRISCV64.AesUserDecode.SailAES128CTRSboxDecode.Part5

namespace Discv5.SendWhoareyou.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedAES128CTRSboxStarts : List Nat := aes128ctrsboxDecodeStarts0 ++ (aes128ctrsboxDecodeStarts1 ++ (aes128ctrsboxDecodeStarts2 ++ (aes128ctrsboxDecodeStarts3 ++ (aes128ctrsboxDecodeStarts4 ++ (aes128ctrsboxDecodeStarts5)))))

theorem aes128ctrsboxDecodeStartsComplete : some (List.range Crypto.AES128CTR.RISCV64.sboxInstructions.length) = some checkedAES128CTRSboxStarts := by
  decide +kernel

theorem aes128ctrsboxDecodeAtStarts (s : RegisterMachine) (profile : UserDecodeProfile s)
    (off : Nat) (h : off ∈ checkedAES128CTRSboxStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128CTR.RISCV64.sboxInstructions) s off := by
  simp only [checkedAES128CTRSboxStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5
  · exact aes128ctrsboxDecodePart0 s profile off h0
  · exact aes128ctrsboxDecodePart1 s profile off h1
  · exact aes128ctrsboxDecodePart2 s profile off h2
  · exact aes128ctrsboxDecodePart3 s profile off h3
  · exact aes128ctrsboxDecodePart4 s profile off h4
  · exact aes128ctrsboxDecodePart5 s profile off h5


end Discv5.SendWhoareyou.RISCV64
