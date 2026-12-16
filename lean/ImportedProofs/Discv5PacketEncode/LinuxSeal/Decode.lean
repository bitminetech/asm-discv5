import ImportedProofs.Discv5PacketEncode.LinuxSeal.Decode0
import ImportedProofs.Discv5PacketEncode.LinuxSeal.Decode1
import ImportedProofs.Discv5PacketEncode.LinuxSeal.Decode2
import ImportedProofs.Discv5PacketEncode.LinuxSeal.Decode3
import ImportedProofs.Discv5PacketEncode.LinuxSeal.Decode4
import ImportedProofs.Discv5PacketEncode.LinuxSeal.Decode5
import ImportedProofs.Discv5PacketEncode.LinuxSeal.Decode6
import ImportedProofs.Discv5PacketEncode.LinuxSeal.Decode7

/- User-mode decoder for the pinned asm-crypto AES-GCM AE image, using the
   instruction indexes from Proofs/RISCV64/Generated/SailAES128GCMAEDecode. -/
namespace Discv5.PacketSeal.RISCV64
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedUserStarts : List Nat := userDecodeStarts0 ++ (userDecodeStarts1 ++ (userDecodeStarts2 ++ (userDecodeStarts3 ++ (userDecodeStarts4 ++ (userDecodeStarts5 ++ (userDecodeStarts6 ++ (userDecodeStarts7)))))))

theorem userDecodeStartsComplete : some (List.range Crypto.AES128GCMAE.RISCV64.instructions.length) = some checkedUserStarts := by
  decide +kernel

theorem userDecodeAtStarts (s : RegisterMachine) (profile : UserDecodeProfile s)
    (off : Nat) (h : off ∈ checkedUserStarts) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAE.RISCV64.instructions) s off := by
  simp only [checkedUserStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact userDecodePart0 s profile off h0
  · exact userDecodePart1 s profile off h1
  · exact userDecodePart2 s profile off h2
  · exact userDecodePart3 s profile off h3
  · exact userDecodePart4 s profile off h4
  · exact userDecodePart5 s profile off h5
  · exact userDecodePart6 s profile off h6
  · exact userDecodePart7 s profile off h7

#print axioms userDecodeStartsComplete
#print axioms userDecodeAtStarts

end Discv5.PacketSeal.RISCV64
