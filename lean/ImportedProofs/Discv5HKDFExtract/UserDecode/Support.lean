import ImportedProofs.Discv5ReseedRISCV64.UserDecode
import Models.RISCV64SailDecodeAES

namespace Discv5.Imported.HKDFExtract.RISCV64.User

open LeanRV64D Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.RISCV64 (Op decodeAtBound)

def wrap (op : Op) : Crypto.AES128CTR.RISCV64.Op :=
  .core (.core (.core op))

def ImageDecodeAt (routine : Routine) (s : RegisterMachine) (off : Nat) : Prop :=
  ∃ (bytes : Nat) (ast : instruction) (legacy : Crypto.AES128CTR.RISCV64.Op),
    decodeResult s (fun idx => routine.image[idx]!.toBitVec) off routine.image.size =
      some (bytes, .ok ast s) ∧
    aesInstruction (bytes, ast) = some legacy ∧
    Option.map wrap (decodeAtBound routine off routine.image.size) = some legacy

end Discv5.Imported.HKDFExtract.RISCV64.User
