import ImportedProofs.Secp256k1PointDouble.RISCV64.UserDecode.FieldAdd00
import ImportedProofs.Secp256k1PointDouble.RISCV64.UserDecode.FieldAdd01
import ImportedProofs.Secp256k1PointDouble.RISCV64.UserDecode.FieldAdd02
import ImportedProofs.Secp256k1PointDouble.RISCV64.UserDecode.FieldAdd03
import ImportedProofs.Secp256k1PointDouble.RISCV64.UserDecode.FieldAdd04
import ImportedProofs.Secp256k1PointDouble.RISCV64.UserDecode.FieldSub00
import ImportedProofs.Secp256k1PointDouble.RISCV64.UserDecode.FieldSub01
import ImportedProofs.Secp256k1PointDouble.RISCV64.UserDecode.FieldSub02
import ImportedProofs.Secp256k1PointDouble.RISCV64.UserDecode.FieldSub03

namespace Discv5.Imported.Secp256k1PointDouble.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.AES128CTR.RISCV64 (decodeChunk)

set_option maxRecDepth 100000
set_option maxHeartbeats 25000000

theorem field_add_user_decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (bound : i < Crypto.P256.ModAdd.RISCV64.instructions.length) :
    ChunkImageDecodeAt aesInstruction decodeChunk Crypto.P256.ModAdd.RISCV64.instructions m i := by
  have total : Crypto.P256.ModAdd.RISCV64.instructions.length = 65 := by decide +kernel
  rw [total] at bound
  by_cases h0 : i < 16
  · exact FieldAdd00Decode m profile i (by
      simp only [FieldAdd00Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases h1 : i < 32
  · exact FieldAdd01Decode m profile i (by
      simp only [FieldAdd01Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases h2 : i < 48
  · exact FieldAdd02Decode m profile i (by
      simp only [FieldAdd02Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases h3 : i < 64
  · exact FieldAdd03Decode m profile i (by
      simp only [FieldAdd03Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  exact FieldAdd04Decode m profile i (by
      simp only [FieldAdd04Indexes, List.mem_cons, List.not_mem_nil]
      omega)

theorem field_sub_user_decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (bound : i < Crypto.P256.ModSub.RISCV64.instructions.length) :
    ChunkImageDecodeAt aesInstruction decodeChunk Crypto.P256.ModSub.RISCV64.instructions m i := by
  have total : Crypto.P256.ModSub.RISCV64.instructions.length = 53 := by decide +kernel
  rw [total] at bound
  by_cases h0 : i < 16
  · exact FieldSub00Decode m profile i (by
      simp only [FieldSub00Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases h1 : i < 32
  · exact FieldSub01Decode m profile i (by
      simp only [FieldSub01Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases h2 : i < 48
  · exact FieldSub02Decode m profile i (by
      simp only [FieldSub02Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  exact FieldSub03Decode m profile i (by
      simp only [FieldSub03Indexes, List.mem_cons, List.not_mem_nil]
      omega)

end Discv5.Imported.Secp256k1PointDouble.RISCV64
