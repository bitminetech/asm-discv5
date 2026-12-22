import ImportedProofs.Discv5ENRDecode.PointReference
import ImportedProofs.Discv5ENRDecode.RISCV64.PointGrant

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


namespace Point

open Crypto.Baseline (Region)
open Crypto.Reference (ByteList)
open Crypto.RISCV64.Linked (Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.ModPow.RISCV64 (read_limbs_of_agreement read_word_of_agreement)
open Expand
  (Entry CallableEntry images scope stack fetchRegion LiftTable image_fits image_address)
variable {s u v : CPU} {base : Addr} {image : LinkedImage} {input : ByteList} {size : Nat}
  {layout : TranslatedMemory} {ram : Addr → Prop} {m start : RegisterMachine}

open Discv5.Imported.Secp256k1Decompress (status)
open Expand (Published SamePublic)
open Crypto.Secp256k1.Decompress.RISCV64 (inputBytes)
open AES128GHASH.RV64 (octets)
open Crypto.Secp256k1.LiftX (bytesAt)

theorem octets_append (m : Arm64.Memory) (p : Addr) (n k : Nat) :
    octets m p (n + k) = octets m p n ++ octets m (p + BitVec.ofNat 64 n) k := by
  simp only [octets, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, BitVec.ofNat_add, BitVec.add_assoc]


theorem Arguments.source_bytes (h : Arguments image s u) :
    (inputBytes u).toList = publishedKey s u.mem := by
  simp only [inputBytes,Crypto.Secp256k1.Decompress.RISCV64.inputBuffer,h.key,bytesAt,Vector.toList,List.toList_toArray]
  rfl

theorem Arguments.public (h : Arguments image s u) (k : Arguments image s v)
    (key : publishedKey s u.mem = publishedKey s v.mem) : SamePublic u v := by
  refine ⟨h.pc.trans k.pc.symm,h.sp.trans k.sp.symm,h.key.trans k.key.symm,
    h.result.trans k.result.symm,?_,h.link.trans k.link.symm⟩
  have eq := h.source_bytes.trans (key.trans k.source_bytes.symm)
  exact Vector.toList_inj.mp eq

attribute [local irreducible] Crypto.Secp256k1.Decompress.reference inputBytes decompressKey

theorem Arguments.result_bytes (h : Arguments image s u) (result : Expand.Published u v)
    {xs : List UInt8} (key : publishedKey s u.mem = xs) :
    v.reg 10 = BitVec.ofNat 64 (status (decompressKey xs)) ∧
      ∀ bytes, decompressKey xs = some bytes → octets v.mem (s.reg 11 + 376#64) 64 = bytes := by
  have spec := Discv5.IDVerify.Supplier.point_reference (inputBytes u)
  rw [h.source_bytes,key] at spec
  have value := result.value
  rw [← spec]
  cases ans : Crypto.Secp256k1.Decompress.reference (inputBytes u) with
  | none =>
    rw [ans] at value
    exact ⟨value,by simp⟩
  | some v' =>
    rw [ans] at value
    refine ⟨value.1,?_⟩
    intro bytes ok
    have written := Discv5.Init.SupplierPoint.read_output (m := v.mem) (p := u.reg 11) v' value.2
    rw [h.result] at written
    exact written.trans (Option.some.inj ok)

end Point

end Discv5.ENRDecode.RISCV64
