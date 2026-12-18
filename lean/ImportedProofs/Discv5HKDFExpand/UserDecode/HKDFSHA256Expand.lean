import ImportedProofs.Discv5HKDFExpand.UserDecode.HKDFSHA256Expand.Part0
import ImportedProofs.Discv5HKDFExpand.UserDecode.HKDFSHA256Expand.Part1
import ImportedProofs.Discv5HKDFExpand.UserDecode.HKDFSHA256Expand.Part2

namespace Discv5.Imported.HKDFExpand.RISCV64.User
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Discv5.Imported.HKDFExtract.RISCV64.User (ImageDecodeAt wrap)

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedHKDFSHA256ExpandStarts : List Nat := hkdfsha256expandDecodeStarts0 ++ (hkdfsha256expandDecodeStarts1 ++ (hkdfsha256expandDecodeStarts2))

theorem hkdfsha256expandDecodeStartsComplete : (instructionStarts (fun idx => Crypto.HKDFSHA256.RISCV64.expand.image[idx]!.toBitVec) Crypto.HKDFSHA256.RISCV64.expand.image.size 0 (Crypto.HKDFSHA256.RISCV64.expand.image.size / 2)) = some checkedHKDFSHA256ExpandStarts := by
  decide +kernel

theorem hkdfsha256expandDecodeAtStarts (s : RegisterMachine) (profile : UserDecodeProfile s)
    (off : Nat) (h : off ∈ checkedHKDFSHA256ExpandStarts) : (ImageDecodeAt Crypto.HKDFSHA256.RISCV64.expand) s off := by
  simp only [checkedHKDFSHA256ExpandStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2
  · exact hkdfsha256expandDecodePart0 s profile off h0
  · exact hkdfsha256expandDecodePart1 s profile off h1
  · exact hkdfsha256expandDecodePart2 s profile off h2

#print axioms hkdfsha256expandDecodeStartsComplete
#print axioms hkdfsha256expandDecodeAtStarts

end Discv5.Imported.HKDFExpand.RISCV64.User
