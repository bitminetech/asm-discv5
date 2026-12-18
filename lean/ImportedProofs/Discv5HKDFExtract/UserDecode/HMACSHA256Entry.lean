import ImportedProofs.Discv5HKDFExtract.UserDecode.HMACSHA256Entry.Part0
import ImportedProofs.Discv5HKDFExtract.UserDecode.HMACSHA256Entry.Part1

namespace Discv5.Imported.HKDFExtract.RISCV64.User
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedHMACSHA256EntryStarts : List Nat := hmacsha256entryDecodeStarts0 ++ (hmacsha256entryDecodeStarts1)

theorem hmacsha256entryDecodeStartsComplete : (instructionStarts (fun idx => Crypto.HMACSHA256.RISCV64.entry.image[idx]!.toBitVec) Crypto.HMACSHA256.RISCV64.entry.image.size 0 (Crypto.HMACSHA256.RISCV64.entry.image.size / 2)) = some checkedHMACSHA256EntryStarts := by
  decide +kernel

theorem hmacsha256entryDecodeAtStarts (s : RegisterMachine) (profile : UserDecodeProfile s)
    (off : Nat) (h : off ∈ checkedHMACSHA256EntryStarts) : (ImageDecodeAt Crypto.HMACSHA256.RISCV64.entry) s off := by
  simp only [checkedHMACSHA256EntryStarts, List.mem_append] at h
  rcases h with h0 | h1
  · exact hmacsha256entryDecodePart0 s profile off h0
  · exact hmacsha256entryDecodePart1 s profile off h1

#print axioms hmacsha256entryDecodeStartsComplete
#print axioms hmacsha256entryDecodeAtStarts

end Discv5.Imported.HKDFExtract.RISCV64.User
