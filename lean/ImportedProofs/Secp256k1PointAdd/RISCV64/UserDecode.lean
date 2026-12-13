import ImportedProofs.Secp256k1PointAdd.RISCV64.UserDecode.Wrapper00
import ImportedProofs.Secp256k1PointAdd.RISCV64.UserDecode.Wrapper01
import ImportedProofs.Secp256k1PointAdd.RISCV64.UserDecode.Wrapper02
import ImportedProofs.Secp256k1PointAdd.RISCV64.UserDecode.Wrapper03
import ImportedProofs.Secp256k1PointAdd.RISCV64.UserDecode.Wrapper04
import ImportedProofs.Secp256k1PointAdd.RISCV64.UserDecode.Wrapper05
import ImportedProofs.Secp256k1PointAdd.RISCV64.UserDecode.Wrapper06
import ImportedProofs.Secp256k1PointAdd.RISCV64.UserDecode.Wrapper07
import ImportedProofs.Secp256k1PointAdd.RISCV64.UserDecode.Wrapper08
import ImportedProofs.Secp256k1PointAdd.RISCV64.UserDecode.Wrapper09
import ImportedProofs.Secp256k1PointAdd.RISCV64.UserDecode.Wrapper10
import ImportedProofs.Secp256k1PointAdd.RISCV64.UserDecode.Wrapper11
import ImportedProofs.Secp256k1PointAdd.RISCV64.UserDecode.Wrapper12
import ImportedProofs.Secp256k1PointAdd.RISCV64.UserDecode.Wrapper13
import ImportedProofs.Secp256k1PointAdd.RISCV64.UserDecode.Wrapper14
import ImportedProofs.Secp256k1PointAdd.RISCV64.UserDecode.Wrapper15
import ImportedProofs.Secp256k1PointAdd.RISCV64.UserDecode.Wrapper16

namespace Discv5.Imported.Secp256k1PointAdd.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 100000
set_option maxHeartbeats 25000000

theorem wrapper_user_decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (bound : i < instructions.length) :
    ChunkImageDecodeAt callerInstruction decodeChunk instructions m i := by
  have total : instructions.length = 271 := by decide +kernel
  rw [total] at bound
  by_cases h0 : i < 16
  · exact Wrapper00Decode m profile i (by
      simp only [Wrapper00Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases h16 : i < 32
  · exact Wrapper01Decode m profile i (by
      simp only [Wrapper01Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases h32 : i < 48
  · exact Wrapper02Decode m profile i (by
      simp only [Wrapper02Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases h48 : i < 64
  · exact Wrapper03Decode m profile i (by
      simp only [Wrapper03Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases h64 : i < 80
  · exact Wrapper04Decode m profile i (by
      simp only [Wrapper04Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases h80 : i < 96
  · exact Wrapper05Decode m profile i (by
      simp only [Wrapper05Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases h96 : i < 112
  · exact Wrapper06Decode m profile i (by
      simp only [Wrapper06Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases h112 : i < 128
  · exact Wrapper07Decode m profile i (by
      simp only [Wrapper07Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases h128 : i < 144
  · exact Wrapper08Decode m profile i (by
      simp only [Wrapper08Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases h144 : i < 160
  · exact Wrapper09Decode m profile i (by
      simp only [Wrapper09Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases h160 : i < 176
  · exact Wrapper10Decode m profile i (by
      simp only [Wrapper10Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases h176 : i < 192
  · exact Wrapper11Decode m profile i (by
      simp only [Wrapper11Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases h192 : i < 208
  · exact Wrapper12Decode m profile i (by
      simp only [Wrapper12Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases h208 : i < 224
  · exact Wrapper13Decode m profile i (by
      simp only [Wrapper13Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases h224 : i < 240
  · exact Wrapper14Decode m profile i (by
      simp only [Wrapper14Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases h240 : i < 256
  · exact Wrapper15Decode m profile i (by
      simp only [Wrapper15Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  exact Wrapper16Decode m profile i (by
      simp only [Wrapper16Indexes, List.mem_cons, List.not_mem_nil]
      omega)

end Discv5.Imported.Secp256k1PointAdd.RISCV64
