import ImportedProofs.Discv5HKDFExtract.UserDecode.HMACSHA256Key.Part0

namespace Discv5.Imported.HKDFExtract.RISCV64.User
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedHMACSHA256KeyStarts : List Nat := hmacsha256keyDecodeStarts0

theorem hmacsha256keyDecodeStartsComplete : (instructionStarts (fun idx => Crypto.HMACSHA256.RISCV64.key.image[idx]!.toBitVec) Crypto.HMACSHA256.RISCV64.key.image.size 0 (Crypto.HMACSHA256.RISCV64.key.image.size / 2)) = some checkedHMACSHA256KeyStarts := by
  decide +kernel

theorem hmacsha256keyDecodeAtStarts (s : RegisterMachine) (profile : UserDecodeProfile s)
    (off : Nat) (h : off ∈ checkedHMACSHA256KeyStarts) : (ImageDecodeAt Crypto.HMACSHA256.RISCV64.key) s off := by
  exact hmacsha256keyDecodePart0 s profile off h

#print axioms hmacsha256keyDecodeStartsComplete
#print axioms hmacsha256keyDecodeAtStarts

end Discv5.Imported.HKDFExtract.RISCV64.User
