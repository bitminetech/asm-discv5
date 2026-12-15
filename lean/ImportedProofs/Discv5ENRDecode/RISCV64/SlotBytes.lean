import ImportedProofs.Discv5ENRDecode.RISCV64.LittleEndian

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

theorem span_octets (p : Addr) (span : PairSpan)
    (slot : slotView m p (BitVec.ofNat 32 span.keyOffset) (BitVec.ofNat 32 span.keyLength)
      (BitVec.ofNat 32 span.valueOffset) (BitVec.ofNat 32 span.valueLength) (BitVec.ofNat 32 span.valueKind))
    (reserved : octets m (p + BitVec.ofNat 64 20) 4 = List.replicate 4 0) :
    octets m p 24 = span.publish := by
  obtain ⟨ko, kl, vo, vl, tag⟩ := slot
  change octets m p (4 + 4 + 4 + 4 + 4 + 4) = _
  rw [Point.octets_append, Point.octets_append, Point.octets_append, Point.octets_append, Point.octets_append]
  change octets m p 4 ++ octets m (p + BitVec.ofNat 64 4) 4 ++
    octets m (p + BitVec.ofNat 64 8) 4 ++ octets m (p + BitVec.ofNat 64 12) 4 ++
    octets m (p + BitVec.ofNat 64 16) 4 ++ octets m (p + BitVec.ofNat 64 20) 4 = _
  rw [reserved, octets32, octets32, octets32, octets32, octets32]
  change m.read32 (p + BitVec.ofNat 64 4) = _ at kl
  change m.read32 (p + BitVec.ofNat 64 8) = _ at vo
  change m.read32 (p + BitVec.ofNat 64 12) = _ at vl
  change m.read32 (p + BitVec.ofNat 64 16) = _ at tag
  rw [ko, kl, vo, vl, tag]
  simp only [four_le]
  have zero : littleEndian 4 0 = List.replicate 4 0 := by decide +kernel
  simp only [PairSpan.publish, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, zero]

theorem spans_octets (spans : List PairSpan)
    (slots : ∀ i (hi : i < spans.length),
      octets m (pairBase s (n + i)) 24 = spans[i].publish) :
    octets m (pairBase s n) (24 * spans.length) = spans.flatMap PairSpan.publish := by
  induction spans generalizing n with
  | nil => rfl
  | cons span rest ih =>
    have top : octets m (pairBase s n) 24 = span.publish := slots 0 (by simp)
    have next : pairBase s n + BitVec.ofNat 64 24 = pairBase s (n+1) := by
      rw [pairBase, pairBase, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
    rw [List.length_cons, show 24 * (rest.length + 1) = 24 + 24 * rest.length by omega,
      Point.octets_append, next, top, List.flatMap_cons, ih]
    intro i hi
    rw [show n + 1 + i = n + (i + 1) by omega]
    exact slots (i + 1) (by simp [hi])

end Discv5.ENRDecode.RISCV64
