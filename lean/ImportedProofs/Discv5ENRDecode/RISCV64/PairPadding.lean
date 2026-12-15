import ImportedProofs.Discv5ENRDecode.RISCV64.Authentication
import ImportedProofs.Discv5ENRDecode.RISCV64.Reserved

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

variable {c : CheckedRecord}

theorem AuthPublication.unchanged (done : AuthPublication s a v record c)
    (b : Buffers s input size) (fit : j + len ≤ 3208) (low : 32 ≤ j)
    (apart : j + len ≤ 128 ∨ 136 ≤ j) : Held s a.mem v.mem j len :=
  (b.hold_word (k := 128) fit (by decide) apart _ _).trans (done.tail.sub low fit)

theorem AuthPublication.zeros (done : AuthPublication s a v record c)
    (res : ScanResult s a input rows m record key) (b : Buffers s input size)
    (empty : BlankOutput s m) (fit : j + len ≤ 3208) (skip : (65 ≤ j ∧ j + len ≤ 72) ∨ 136 ≤ j)
    (apart : ∀ k, k < record.pairs.length → j + len ≤ 136 + 24*k ∨ 136 + 24*k + 20 ≤ j) :
    outputBytes s v.mem j len = List.replicate len 0 := by
  have initial : Held s m (scanMemory s input rows (savedSignature s m)) j len :=
    (b.hold_local fit 120 (by decide) m _).trans (b.hold_word (k := 72) fit (by decide) (by omega) _ _)
  have kept := res.output.reserved b fit (by omega) (by omega) (fun k _ hi => apart k (by omega))
  exact ((initial.trans kept).trans (done.unchanged b fit (by omega) (by omega))).bytes.trans
    (empty.slice fit b.output.valid)

theorem AuthPublication.pair_bytes (done : AuthPublication s a v record c)
    (res : ScanResult s a input rows m record key) (b : Buffers s input size) (empty : BlankOutput s m)
    (small : input.bytes.size ≤ 300) (parsed : Discv5.RLPDecode.reference .enr input.bytes = .ok rows)
    (shape : Portable.acceptedPrefix input.bytes rows) :
    ∃ spans, recordSpans record = .ok spans ∧ spans.length = record.pairs.length ∧
      octets v.mem (s.reg 12 + 136#64) 3072 =
        spans.flatMap PairSpan.publish ++ List.replicate (24 * (128 - spans.length)) 0 := by
  obtain ⟨spans, encoded, count, words⟩ := res.spans b parsed small shape (m' := v.mem)
    (fun j hj => done.unchanged b (by omega) (by omega) (by omega))
  refine ⟨spans, encoded, count, ?_⟩
  have lim := res.required.count
  have table := spans_octets (m := v.mem) (s := s) (n := 0) spans (by
    intro i hi
    rw [Nat.zero_add]
    apply span_octets (pairBase s i) spans[i] (words i hi)
    rw [pairBase, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact done.zeros (j := 136 + 24 * i + 20) (len := 4) res b empty (by omega) (by omega)
      (by intro k hk; omega))
  rw [show 3072 = 24 * spans.length + 24 * (128 - spans.length) by omega, Point.octets_append]
  apply congrArg₂ List.append table
  rw [BitVec.add_assoc, show 136#64 = BitVec.ofNat 64 136 from rfl, ← BitVec.ofNat_add]
  exact done.zeros (j := 136 + 24 * spans.length) (len := 24 * (128 - spans.length)) res b empty
    (by omega) (by omega) (by intro k hk; omega)

end Discv5.ENRDecode.RISCV64
