import ImportedProofs.Discv5HKDFExtract.UserDecode.HMACSHA256Finish.Part0

namespace Discv5.Imported.HKDFExtract.RISCV64.User
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedHMACSHA256FinishStarts : List Nat := hmacsha256finishDecodeStarts0

theorem hmacsha256finishDecodeStartsComplete : (instructionStarts (fun idx => Crypto.HMACSHA256.RISCV64.finish.image[idx]!.toBitVec) Crypto.HMACSHA256.RISCV64.finish.image.size 0 (Crypto.HMACSHA256.RISCV64.finish.image.size / 2)) = some checkedHMACSHA256FinishStarts := by
  decide +kernel

theorem hmacsha256finishDecodeAtStarts (s : RegisterMachine) (profile : UserDecodeProfile s)
    (off : Nat) (h : off ∈ checkedHMACSHA256FinishStarts) : (ImageDecodeAt Crypto.HMACSHA256.RISCV64.finish) s off := by
  exact hmacsha256finishDecodePart0 s profile off h

#print axioms hmacsha256finishDecodeStartsComplete
#print axioms hmacsha256finishDecodeAtStarts

end Discv5.Imported.HKDFExtract.RISCV64.User
