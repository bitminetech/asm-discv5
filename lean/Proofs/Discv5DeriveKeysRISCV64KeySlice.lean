import Proofs.Discv5DeriveKeysRISCV64OuterTail

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open LeanRV64D
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.RISCV64.Linked (Images Loaded Replay)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.Keccak256 (byteLength DecodedBytes CodeLoaded)
open Crypto.ARM64.Imported (address_reconstruct allPerm_true_iff)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxHeartbeats 4500000
set_option maxRecDepth 40000

variable {base : Addr} {s t u v : CPU} {op : Op} {off : Nat} {bytes : List (Array UInt8)}

open private decoded_of_fetch from ImportedProofs.Secp256k1ECDH.RISCV64.Platform

def Section (off : Nat) (bytes : List (Array UInt8)) : Prop :=
  ∃ before after, instructions = before ++ bytes ++ after ∧ byteLength before = off

private theorem section_at (n k off : Nat) (address : byteLength (instructions.take n) = off) :
    Section off ((instructions.drop n).take k) := by
  refine ⟨instructions.take n, (instructions.drop n).drop k, ?_, address⟩
  rw [List.append_assoc, List.take_append_drop, List.take_append_drop]

theorem Slice.section {off bytes} (slice : Slice off bytes) : Section off bytes := by
  cases slice with
  | check => exact section_at 20 114 _ (by decide +kernel)
  | setup => exact section_at 134 8 _ (by decide +kernel)
  | affine => exact section_at 142 3 _ (by decide +kernel)
  | before => exact section_at 145 2 _ (by decide +kernel)
  | after => exact section_at 148 70 _ (by decide +kernel)
  | leave => exact section_at 218 15 _ (by decide +kernel)

theorem first_section : Section 0 (instructions.take 20) := section_at 0 20 _ rfl

private theorem whole_decode {c : Array UInt8}
    (decoded : Secp256k1PointMul.RISCV64.decodeChunk c = some op) :
    Secp256k1PublicKey.RISCV64.decodeChunk c = some (.core op) := by
  have different : c ≠ #[147, 226, 34, 0] := by
    intro eq
    rw [eq, show Secp256k1PointMul.RISCV64.decodeChunk #[147, 226, 34, 0] = none by decide +kernel] at decoded
    contradiction
  rw [Secp256k1PublicKey.RISCV64.decodeChunk, if_neg different, decoded]
  rfl

theorem Section.site (slice : Section off bytes)
    (loaded : Loaded (part (base + BitVec.ofNat 64 off) bytes) s.mem)
    (fetch : (part (base + BitVec.ofNat 64 off) bytes).fetch () s = some op) :
    ∃ pos, Nonempty (DecodedBytes Secp256k1PublicKey.RISCV64.decodeChunk
      Secp256k1PublicKey.RISCV64.Op.width instructions 0 pos (.core op)) ∧
      s.pc = base + BitVec.ofNat 64 pos := by
  have decoded := decoded_of_fetch loaded fetch
  let idx := (s.pc - (base + BitVec.ofNat 64 off)).toNat
  obtain ⟨site⟩ := (part (base + BitVec.ofNat 64 off) bytes).decoded_bytes decoded
  obtain ⟨before, after, partition, length⟩ := slice
  have located : idx = 0 + byteLength site.before := site.address
  have pieces : bytes = site.before ++ site.bytes :: site.after := site.partition
  refine ⟨off + idx, ⟨⟨before ++ site.before, site.bytes, site.after ++ after, ?_, ?_,
    whole_decode site.decoded, site.size⟩⟩, ?_⟩
  · exact partition.trans ((congrArg (fun xs => before ++ xs ++ after) pieces).trans
      (by simp only [List.append_assoc, List.cons_append]))
  · have sum (a b : List (Array UInt8)) : byteLength (a ++ b) = byteLength a + byteLength b := by simp [byteLength]
    rw [located, sum, length, Nat.zero_add, Nat.zero_add]
  · rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact (address_reconstruct _ _).symm

end Discv5.Imported.Secp256k1ECDH.RISCV64
