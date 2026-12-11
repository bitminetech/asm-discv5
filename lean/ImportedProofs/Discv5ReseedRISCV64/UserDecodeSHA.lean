import ImportedProofs.Discv5ReseedRISCV64.UserDecodePart0
import ImportedProofs.Discv5ReseedRISCV64.UserDecodePart1
import ImportedProofs.Discv5ReseedRISCV64.UserDecodePart2
import ImportedProofs.Discv5ReseedRISCV64.UserDecodePart3

namespace Discv5.Reseed.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedSHA256Starts : List Nat := sha256DecodeStarts0 ++ (sha256DecodeStarts1 ++ (sha256DecodeStarts2 ++ (sha256DecodeStarts3)))

theorem sha256DecodeStartsComplete : shaInstructionStarts = some checkedSHA256Starts := by
  decide +kernel

theorem sha256DecodeAtStarts (s : RegisterMachine) (profile : UserDecodeProfile s)
    (off : Nat) (h : off ∈ checkedSHA256Starts) : SHAImageDecodeAt s off := by
  simp only [checkedSHA256Starts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3
  · exact sha256DecodePart0 s profile off h0
  · exact sha256DecodePart1 s profile off h1
  · exact sha256DecodePart2 s profile off h2
  · exact sha256DecodePart3 s profile off h3

theorem shaUserCertificate (m : RegisterMachine) (profile : UserDecodeProfile m)
    (off : Nat) (member : off ∈ shaStarts) : SHAImageDecodeAt m off := by
  apply sha256DecodeAtStarts m profile off
  simpa only [shaStarts, sha256DecodeStartsComplete, Option.getD_some] using member

end Discv5.Reseed.RISCV64
