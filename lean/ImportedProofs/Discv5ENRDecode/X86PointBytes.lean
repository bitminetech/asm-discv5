import ImportedProofs.Discv5ENRDecode.X86PointInvoke

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.P256.ModPow.X86_64 (Readable Writable read_limbs_of_agreement read_word_of_agreement)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModPow (encodeMont)
open Discv5.Imported.Secp256k1LiftX (prime sqrtExponent)
open Rlp.Reference (Record)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000



variable {p : Val} {extent : Nat}

open Discv5.Copy.X86_64 (readBytes)
open Crypto.Kzg.FrFromDigest (digest_words_value digestAt digestValue)
open Crypto.X86_64 (byteView byteView_read)
open AES128GHASH.RV64 (octets)
open EthLib.Base hiding readBytes
open Discv5.Imported.Secp256k1Decompress (readCoordinate)

theorem copied_octets (m : Mem) (p : Val) (n : Nat) :
    (readBytes m p n).map UInt8.ofBitVec = octets (byteView m) p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [readBytes, List.map_cons, ih]
    unfold octets
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · simp [byteView_read]
    · apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply, Nat.succ_eq_add_one, BitVec.ofNat_add, BitVec.add_assoc]
      rw [BitVec.add_comm (1 : Val)]
      rfl

theorem read_coordinate (xs : List UInt8) : readCoordinate xs = ByteOrder.ofBE xs := by
  rw [ByteOrder.ofBE_eq_foldl]; rfl

theorem point_input (t : Cpu) :
    decompressKey ((readBytes t.mem (t.regs.get .rdi) 33).map UInt8.ofBitVec) =
      Discv5.Imported.Secp256k1Decompress.reference (Discv5.Imported.Secp256k1Decompress.X86_64.inputTag t) (Discv5.Imported.Secp256k1Decompress.X86_64.inputX t) := by
  rw [decompressKey, readBytes, List.map_cons, List.headD_cons, List.tail_cons, read_coordinate, copied_octets]
  rw [Discv5.Imported.Secp256k1Decompress.X86_64.inputX, digest_words_value]
  simp only [digestValue, digestAt, Vector.toList_mk]
  rfl

end Discv5.ENRDecode.X86_64
