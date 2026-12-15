import ImportedProofs.Discv5ENRDecode.RISCV64.EndpointScan
import ImportedProofs.Discv5ENRDecode.RISCV64.PointBytes

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Crypto.Baseline (Region)
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell entry_read64_cells caller_region_read)
open Rlp.Reference (Record recordAt)
open AES128GHASH.RV64 (octets)
open EthLib.Networking.Enr (Enr)
open EthLib.Serialization.Rlp (Item)
variable {s u v t a : CPU} {linked : LinkedImage} {input : ByteList} {size : Nat} {rows : Array Record}
  {record : Enr} {key : ByteArray} {bytes : List UInt8} {m m' last : Memory} {spans : List PairSpan}
  {n j i k len width : Nat} {pairs : List (ByteArray × Item)}

theorem low_byte {w : Nat} (v : BitVec w) (i : Nat) :
    UInt8.ofNat (v.toNat / 256 ^ i) = UInt8.ofBitVec (v.extractLsb' (8 * i) 8) := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  rfl

theorem octets32 (m : Memory) (p : Addr) :
    octets m p 4 = littleEndian 4 (m.read32 p).toNat := by
  unfold octets littleEndian
  apply List.map_congr_left
  intro i hi
  have h := List.mem_range.mp hi
  rw [low_byte]
  apply UInt8.eq_of_toBitVec_eq
  change m.read8 (p + BitVec.ofNat 64 i) = (m.read32 p).extractLsb' (8 * i) 8
  interval_cases i <;> apply BitVec.eq_of_getLsbD_eq <;> intro k bit
  all_goals interval_cases k
  all_goals
    simp only [Arm64.Memory.read32]
    repeat' first | rw [BitVec.getLsbD_extractLsb'] | rw [BitVec.getLsbD_append]
    rfl

theorem octets64 (m : Memory) (p : Addr) :
    octets m p 8 = littleEndian 8 (m.read64 p).toNat := by
  apply List.map_congr_left
  intro i hi
  have k := List.mem_range.mp hi
  rw [← read64_byte m _ ⟨i, k⟩]
  exact (low_byte (m.read64 p) i).symm

theorem four_le (n : Nat) : littleEndian 4 (BitVec.ofNat 32 n).toNat = littleEndian 4 n := by
  unfold littleEndian
  apply List.map_congr_left
  intro i hi
  have h := List.mem_range.mp hi
  apply UInt8.toNat_inj.mp
  change ((BitVec.ofNat 32 n).toNat / 256 ^ i) % 256 = (n / 256 ^ i) % 256
  rw [BitVec.toNat_ofNat]
  have options : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases options with rfl | rfl | rfl | rfl <;> omega

end Discv5.ENRDecode.RISCV64
