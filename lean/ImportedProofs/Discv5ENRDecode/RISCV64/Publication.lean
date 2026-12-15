import ImportedProofs.Discv5ENRDecode.RISCV64.PairPadding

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

theorem AuthPublication.count_bytes (done : AuthPublication s a v record (checkedRecord record key bytes))
    (res : ScanResult s a input rows m record key) :
    octets v.mem (s.reg 12 + BitVec.ofNat 64 128) 8 = littleEndian 8 record.pairs.length := by
  have keep := (done.tail.sub (k := 128) (width := 8) (by decide) (by decide)).word
  change outputBytes s v.mem 128 8 = _
  rw [output_word, keep, counted, read64_write64, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (res.required.count.trans_lt (by decide))]

theorem AuthPublication.header (done : AuthPublication s a v record (checkedRecord record key bytes))
    (res : ScanResult s a input rows m record key) (b : Buffers s input size)
    (empty : BlankOutput s m) :
    octets v.mem (s.reg 12) 80 =
      (checkedRecord record key bytes).nodeId.toArray.toList ++ key.data.toList ++
      List.replicate 7 0 ++ littleEndian 8 record.seq.toNat := by
  have pub : octets v.mem (s.reg 12 + BitVec.ofNat 64 32) 33 = key.data.toList :=
    (done.unchanged b (j := 32) (len := 33) (by decide) (by decide) (by decide)).bytes.trans res.key
  have gap : octets v.mem (s.reg 12 + BitVec.ofNat 64 65) 7 = List.replicate 7 0 :=
    done.zeros (j := 65) (len := 7) res b empty (by decide) (by decide) (by intro k _; omega)
  have seq : octets v.mem (s.reg 12 + BitVec.ofNat 64 72) 8 = littleEndian 8 record.seq.toNat := by
    change outputBytes s v.mem 72 8 = _
    rw [output_word, (done.unchanged b (j := 72) (len := 8) (by decide) (by decide) (by decide)).word,
      res.number, res.required.seq]
    rfl
  change octets _ _ (32 + 33 + 7 + 8) = _
  rw [Point.octets_append, Point.octets_append, Point.octets_append, done.node, pub, gap, seq]
  rfl

theorem AuthPublication.publish (done : AuthPublication s a v record (checkedRecord record key bytes))
    (res : ScanResult s a input rows m record key) (b : Buffers s input size) (empty : BlankOutput s m)
    (small : input.bytes.size ≤ 300) (parsed : Discv5.RLPDecode.reference .enr input.bytes = .ok rows)
    (shape : Portable.acceptedPrefix input.bytes rows)
    (success : reference size input.bytes = .checked (checkedRecord record key bytes)) :
    (checkedRecord record key bytes).publish = .ok (octets v.mem (s.reg 12) 3208) := by
  obtain ⟨spans, encoded, count, tail⟩ := done.pair_bytes res b empty small parsed shape
  have seen : ObservedEndpoints s v.mem (checkedEndpointBytes (checkedRecord record key bytes)) := by
    rw [← endpointsAfter_checked success]
    exact (res.endpoints b (Discv5.RLPDecode.canonical_table parsed).1 empty).transfer
      (done.unchanged b (by decide) (by decide) (by decide))
  change (checkedRecord record key bytes).publish = .ok (octets _ _ (80 + 48 + 8 + 3072))
  rw [Point.octets_append, Point.octets_append, Point.octets_append, done.header res b empty,
    seen.published, done.count_bytes res]
  change (checkedRecord record key bytes).publish = .ok (_ ++ octets v.mem (s.reg 12 + 136#64) 3072)
  rw [tail, CheckedRecord.publish,
    show recordSpans (checkedRecord record key bytes).record = .ok spans from encoded]
  simp only [bind, Except.bind, pure, Except.pure, endpointBytes, checkedRecord, count, List.append_assoc]

end Discv5.ENRDecode.RISCV64
