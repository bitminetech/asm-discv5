import ImportedProofs.Discv5ENRDecode.RISCV64.EndpointBytes
import ImportedProofs.Discv5ENRDecode.RISCV64.SlotBytes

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

open Crypto.ARM64.Imported (write32_cells_outside caller_outside_delta)

theorem Buffers.hold_component (b : Buffers s input size) (fit : j + len ≤ 3208)
    (room : n < 128) (sep : j + len ≤ 136 + 24*n ∨ 136 + 24*n + 20 ≤ j)
    (off : Nat) (bound : off + 4 ≤ 20) (m : Memory) (x : BitVec 32) :
    Held s m (m.write32 (pairBase s n + BitVec.ofNat 64 off) x) j len := by
  intro d low high
  rw [pairBase, BitVec.add_assoc, ← BitVec.ofNat_add]
  have size : 136 + 24*n + off + 4 ≤ 3208 := by omega
  exact write32_cells_outside _ _ _ _ (caller_outside_delta _
    (regionSlice_valid _ _ 4 b.output.valid size) _ (b.apart fit size (by omega) d low high))

theorem Buffers.hold_pair_words (b : Buffers s input size) (fit : j + len ≤ 3208)
    (room : n < 128) (sep : j + len ≤ 136 + 24*n ∨ 136 + 24*n + 20 ≤ j)
    (m : Memory) (key value : Record) : Held s m (putPair m (pairBase s n) key value) j len := by
  have first := b.hold_component fit room sep 0 (by decide) m (BitVec.ofNat 32 key.offset)
  rw [BitVec.add_zero] at first
  unfold putPair
  cases Portable.rowValueFields value
  exact (((first.trans (b.hold_component fit room sep 4 (by decide) _ _)).trans
    (b.hold_component fit room sep 16 (by decide) _ _)).trans
    (b.hold_component fit room sep 8 (by decide) _ _)).trans
    (b.hold_component fit room sep 12 (by decide) _ _)

theorem Emitted.reserved (em : Emitted s input rows i n m last pairs)
    (b : Buffers s input size) (fit : j + len ≤ 3208)
    (opt : j + len ≤ 80 ∨ 128 ≤ j) (pub : 65 ≤ j)
    (sep : ∀ k, n ≤ k → k < n + pairs.length → j + len ≤ 136 + 24*k ∨ 136 + 24*k + 20 ≤ j) :
    Held s m last j len := by
  induction em with
  | done => exact fun _ _ _ => rfl
  | @step i n m mid last pairs inside present kind room accepted writes tail ih =>
    rw [List.length_cons] at sep
    have keep : Held s m mid j len := by
      rw [writes.mem]
      exact ((b.hold_local fit 112 (by decide) m _).trans
        (b.hold_pair_words fit room (sep n le_rfl (by omega)) _ _ _)).trans
        (b.hold_fields fit opt (.inr pub) _ _ _)
    exact keep.trans (ih (fun k lo hi => sep k (by omega) (by omega)))

end Discv5.ENRDecode.RISCV64
