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
open Discv5.Imported.Secp256k1Decompress.RISCV64
  (Entry CallableEntry images scope stack fetchRegion LiftTable image_fits image_address)
variable {s u v : CPU} {base : Addr} {image : LinkedImage} {input : ByteList} {size : Nat}
  {layout : TranslatedMemory} {ram : Addr → Prop} {m start : RegisterMachine}

open Discv5.Imported.Secp256k1Decompress (coordinateAt readCoordinate status)
open Discv5.Imported.Secp256k1Decompress.RISCV64 (inputTag inputX outputAt Result SamePublic)
open Crypto.Kzg.FrFromDigest (digest_words_value digestAt digestValue)
open AES128GHASH.RV64 (octets)
open EthLib.Base.ByteOrder (ofBE ofBE_eq_foldl)

theorem octets_append (m : Arm64.Memory) (p : Addr) (n k : Nat) :
    octets m p (n + k) = octets m p n ++ octets m (p + BitVec.ofNat 64 n) k := by
  simp only [octets, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, BitVec.ofNat_add, BitVec.add_assoc]


theorem head_octet (mem : Memory) (p : Addr) :
    octets mem p 33 = UInt8.ofBitVec (mem.read8 p) :: octets mem (p + 1#64) 32 := by
  rw [octets_append mem p 1 32]
  simp [show octets mem p 1 = [UInt8.ofBitVec (mem.read8 p)] by simp [octets]]

theorem args_values (u : CPU) (xs : List UInt8) (key : octets u.mem (u.reg 10) 33 = xs) :
    inputTag u = (xs.headD 0).toNat ∧ inputX u = readCoordinate xs.tail := by
  rw [← key, head_octet, List.headD_cons, List.tail_cons, inputX, digest_words_value]
  have coord (bs : List UInt8) : readCoordinate bs = ofBE bs := by rw [ofBE_eq_foldl]; rfl
  rw [coord]
  simp only [digestValue, digestAt, Vector.toList_mk]
  exact ⟨rfl, trivial⟩

theorem Arguments.public (h : Arguments image s u) (k : Arguments image s v)
    (key : publishedKey s u.mem = publishedKey s v.mem) : SamePublic u v := by
  have left := args_values u (publishedKey s u.mem) (by rw [h.key]; rfl)
  have right := args_values v (publishedKey s u.mem) (by rw [k.key, key]; rfl)
  exact ⟨h.pc.trans k.pc.symm, h.sp.trans k.sp.symm, h.key.trans k.key.symm,
    h.result.trans k.result.symm, h.link.trans k.link.symm, left.1.trans right.1.symm,
    left.2.trans right.2.symm⟩

theorem coordinate_octets (mem : Memory) (p : Addr) : coordinateAt mem p = octets mem p 32 := by
  apply List.ext_getElem
  · simp [coordinateAt, octets]
  · intro i hi hj
    simp only [coordinateAt, octets, List.getElem_ofFn, List.getElem_map, List.getElem_range]

theorem Arguments.result_bytes (h : Arguments image s u) (result : Result u v)
    {xs : List UInt8} (key : publishedKey s u.mem = xs) :
    v.reg 10 = BitVec.ofNat 64 (status (decompressKey xs)) ∧
      ∀ bytes, decompressKey xs = some bytes → octets v.mem (s.reg 11 + 376#64) 64 = bytes := by
  have vals := args_values u xs (by rw [h.key]; exact key)
  have eq : Discv5.Imported.Secp256k1Decompress.reference (inputTag u) (inputX u) = decompressKey xs := by
    rw [vals.1, vals.2]; rfl
  refine ⟨result.status.trans (by rw [eq]), ?_⟩
  intro bytes ok
  have written := result.result
  rw [eq, ok] at written
  change outputAt u v = bytes at written
  rw [outputAt, Discv5.Imported.Secp256k1Decompress.RISCV64.destination, h.result,
    coordinate_octets, coordinate_octets] at written
  exact (octets_append _ _ 32 32).trans written

end Point

end Discv5.ENRDecode.RISCV64
