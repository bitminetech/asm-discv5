import Proofs.AES128GCMAE.RISCVWrapper
import ImportedProofs.Discv5MessageDecrypt.RISCV64.HashUserProjected
import ImportedProofs.Discv5ReseedRISCV64.UserDecode
import Models.AES128GCMAEImage

/- User-mode decoder for the pinned asm-crypto AES-GCM AE image, using the
   instruction indexes from Proofs/RISCV64/Generated/SailAES128GCMAEDecode. -/
namespace Discv5.PacketSeal.RISCV64
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private theorem agreeCons {P : Nat → Prop} {start : Nat} {starts : List Nat}
    (h : P start) (hs : ∀ off ∈ starts, P off) :
    ∀ off ∈ start :: starts, P off := by
  intro off hoff
  rcases List.mem_cons.mp hoff with rfl | hmem
  · exact h
  · exact hs off hmem

private theorem agrees_a8 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAE.RISCV64.instructions) s 0xa8 := by
  reseed_sail_decode32 (0x36813b03#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAE.RISCV64.instructions[idx]!) 0xa8)

private theorem agrees_a9 (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAE.RISCV64.instructions) s 0xa9 := by
  reseed_sail_decode32 (0x37013b83#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAE.RISCV64.instructions[idx]!) 0xa9)

private theorem agrees_aa (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAE.RISCV64.instructions) s 0xaa := by
  reseed_sail_decode32 (0x37813c03#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAE.RISCV64.instructions[idx]!) 0xaa)

private theorem agrees_ab (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAE.RISCV64.instructions) s 0xab := by
  reseed_sail_decode32 (0x38013c83#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAE.RISCV64.instructions[idx]!) 0xab)

private theorem agrees_ac (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAE.RISCV64.instructions) s 0xac := by
  reseed_sail_decode32 (0x38813d03#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAE.RISCV64.instructions[idx]!) 0xac)

private theorem agrees_ad (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAE.RISCV64.instructions) s 0xad := by
  reseed_sail_decode32 (0x39013d83#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAE.RISCV64.instructions[idx]!) 0xad)

private theorem agrees_ae (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAE.RISCV64.instructions) s 0xae := by
  reseed_sail_decode32 (0x3a010113#32) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAE.RISCV64.instructions[idx]!) 0xae)

private theorem agrees_af (s : RegisterMachine)
    (profile : UserDecodeProfile s) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAE.RISCV64.instructions) s 0xaf := by
  reseed_sail_decode16 (0x8082#16) in s under profile as aesInstruction
    agrees ((fun idx => Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAE.RISCV64.instructions[idx]!) 0xaf)

def userDecodeStarts7 : List Nat := [0xa8, 0xa9, 0xaa, 0xab, 0xac, 0xad, 0xae, 0xaf]

theorem userDecodePart7 (s : RegisterMachine) (profile : UserDecodeProfile s)
    (off : Nat) (h : off ∈ userDecodeStarts7) : (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAE.RISCV64.instructions) s off :=
  (agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAE.RISCV64.instructions) s) (agrees_a8 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAE.RISCV64.instructions) s) (agrees_a9 s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAE.RISCV64.instructions) s) (agrees_aa s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAE.RISCV64.instructions) s) (agrees_ab s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAE.RISCV64.instructions) s) (agrees_ac s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAE.RISCV64.instructions) s) (agrees_ad s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAE.RISCV64.instructions) s) (agrees_ae s profile) (
      agreeCons (P := (ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk Crypto.AES128GCMAE.RISCV64.instructions) s) (agrees_af s profile) (
      (by simp)))))))))) off h

end Discv5.PacketSeal.RISCV64
