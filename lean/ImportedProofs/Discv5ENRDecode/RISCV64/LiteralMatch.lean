import ImportedProofs.Discv5ENRDecode.RISCV64.PackedKeys

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Crypto.Reference (ByteList)
open Rlp.Reference (Record recordAt WellFormed)
open Portable (sequenceShape acceptedPrefix)

variable {linked : LinkedImage} {s u v : CPU} {size : Nat} {input : ByteList} {rows : Array Record}

open Portable (wireRowBytes)
open EthLib.Networking.Enr (keyLt)
variable {prev key : Record} {wire : ByteArray}

open EthLib.Networking.Enr (KEY_ID KEY_IP KEY_IP6 KEY_UDP KEY_UDP6)

theorem branch_mismatch {a b : Addr} {p : Prop} (h : a = b ↔ p) :
    Branch.taken .ne a b = true ↔ ¬p := by simp [Branch.taken, h]

theorem Literals.match0 (k : Literals linked u) (fit : key.offset + key.length ≤ wire.size)
    (width : key.length = 2) :
    Branch.taken .ne (name2 wire key) ((readValue u.mem (keysBase linked + 0#64) 2).zeroExtend 64) = true ↔
    wireRowBytes wire key ≠ KEY_ID := by
  have loaded : (readValue u.mem (keysBase linked + 0#64) 2).zeroExtend 64 = pack2 (0x69 : UInt8).toBitVec (0x64 : UInt8).toBitVec := by
    rw [k.read_half 0 (by decide)]
    decide +kernel
  rw [loaded]
  exact branch_mismatch (name2_eq fit width 105 100)

theorem Literals.match2 (k : Literals linked u) (fit : key.offset + key.length ≤ wire.size)
    (width : key.length = 2) :
    Branch.taken .ne (name2 wire key) ((readValue u.mem (keysBase linked + 2#64) 2).zeroExtend 64) = true ↔
    wireRowBytes wire key ≠ schemeV4 := by
  have loaded : (readValue u.mem (keysBase linked + 2#64) 2).zeroExtend 64 = pack2 (0x76 : UInt8).toBitVec (0x34 : UInt8).toBitVec := by
    rw [k.read_half 2 (by decide)]
    decide +kernel
  rw [loaded]
  exact branch_mismatch (name2_eq fit width 118 52)

theorem Literals.match4 (k : Literals linked u) (fit : key.offset + key.length ≤ wire.size)
    (width : key.length = 2) :
    Branch.taken .ne (name2 wire key) ((readValue u.mem (keysBase linked + 4#64) 2).zeroExtend 64) = true ↔
    wireRowBytes wire key ≠ KEY_IP := by
  have loaded : (readValue u.mem (keysBase linked + 4#64) 2).zeroExtend 64 = pack2 (0x69 : UInt8).toBitVec (0x70 : UInt8).toBitVec := by
    rw [k.read_half 4 (by decide)]
    decide +kernel
  rw [loaded]
  exact branch_mismatch (name2_eq fit width 105 112)

theorem Literals.match8 (k : Literals linked u) (fit : key.offset + key.length ≤ wire.size)
    (width : key.length = 3) :
    Branch.taken .ne (name3 wire key) ((u.mem.read32 (keysBase linked + 8#64)).zeroExtend 64) = true ↔
    wireRowBytes wire key ≠ KEY_UDP := by
  have loaded : (u.mem.read32 (keysBase linked + 8#64)).zeroExtend 64 = pack3 (0x75 : UInt8).toBitVec (0x64 : UInt8).toBitVec (0x70 : UInt8).toBitVec := by
    rw [k.read_word 8 (by decide)]
    decide +kernel
  rw [loaded]
  exact branch_mismatch (name3_eq fit width 117 100 112)

theorem Literals.match12 (k : Literals linked u) (fit : key.offset + key.length ≤ wire.size)
    (width : key.length = 3) :
    Branch.taken .ne (name3 wire key) ((u.mem.read32 (keysBase linked + 12#64)).zeroExtend 64) = true ↔
    wireRowBytes wire key ≠ KEY_IP6 := by
  have loaded : (u.mem.read32 (keysBase linked + 12#64)).zeroExtend 64 = pack3 (0x69 : UInt8).toBitVec (0x70 : UInt8).toBitVec (0x36 : UInt8).toBitVec := by
    rw [k.read_word 12 (by decide)]
    decide +kernel
  rw [loaded]
  exact branch_mismatch (name3_eq fit width 105 112 54)

theorem Literals.match16 (k : Literals linked u) (fit : key.offset + key.length ≤ wire.size)
    (width : key.length = 4) :
    Branch.taken .ne (name4 wire key) ((u.mem.read32 (keysBase linked + 16#64)).zeroExtend 64) = true ↔
    wireRowBytes wire key ≠ KEY_UDP6 := by
  have loaded : (u.mem.read32 (keysBase linked + 16#64)).zeroExtend 64 = pack4 (0x75 : UInt8).toBitVec (0x64 : UInt8).toBitVec (0x70 : UInt8).toBitVec (0x36 : UInt8).toBitVec := by
    rw [k.read_word 16 (by decide)]
    decide +kernel
  rw [loaded]
  exact branch_mismatch (name4_eq fit width 117 100 112 54)

end Discv5.ENRDecode.RISCV64
