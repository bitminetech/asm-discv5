import ImportedProofs.Secp256k1PublicKey.RISCV64.Calls
import Proofs.X25519Invert.RISCV64Copy

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.X25519.Invert.RISCV64 (scalar execute copyPrefix copy_prefix transfer transfer_effect)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.Keccak256 (byteLength)

def capture : List Crypto.X25519.Invert.RISCV64.Op :=
  [scalar (.store .double 14 2 0) 2, scalar (.store .double 15 2 8) 2,
   scalar (.store .double 16 2 16) 2, scalar (.store .double 17 2 24) 2]

def tablePointer (low : Addr) : List Crypto.X25519.Invert.RISCV64.Op :=
  [scalar (.auipc 6 0x3000) 4, scalar (.addi 6 6 low) 4]

def copyXY := copyPrefix 6 2 0 32 4 2 8
def copyZ := copyPrefix 6 2 40 96 4 2 4

def prepareOps := capture ++ tablePointer (-0x3be#64) ++ copyXY ++ tablePointer (-0x4c6#64) ++ copyZ

set_option maxRecDepth 18000 in
theorem prepare_code :
    ((instructions.drop 130).take 32).mapM decodeChunk = some (prepareOps.map Op.core) ∧
    byteLength (instructions.take 130) = 0x1ae := by decide +kernel

end Discv5.Imported.Secp256k1PublicKey.RISCV64
