import ImportedProofs.Discv5ENRDecode.RISCV64.KeptFields

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Rlp.Reference
open Portable (wireRowBytes)
open EthLib.Networking.Enr (Enr KEY_ID KEY_IP KEY_UDP KEY_IP6 KEY_UDP6 keyLt checkKeys flatten)
open EthLib.Serialization.Rlp (Item)
open Crypto.Reference (ByteList)

variable {wire : ByteArray} {rows : Array Record} {i n : Nat} {key value : Record} {s t : CPU}
  {m last : Memory} {flags count : Addr} {prev : Option Record} {result : Bool} {input : ByteList}

open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta write64_cells_outside
  read32_of_cells entry_read64_cells read8_of_cell)
open Portable (PairOutputRows pairRowWords)

variable {size j k len width : Nat} {m' m'' : Memory} {pairs : List (ByteArray × Item)}

theorem Held.field (h : Held s m m' j 20) (off : Nat) (fit : off + 4 ≤ 20) :
    m'.read32 (fieldPtr s j + BitVec.ofNat 64 off) = m.read32 (fieldPtr s j + BitVec.ofNat 64 off) := by
  rw [field_shift]
  exact (h.sub (k := j+off) (by omega) (by omega)).small

theorem Held.slot (h : Held s m m' j 20)
    (written : pairRowWords (slotView m) (fieldPtr s j) key value) :
    pairRowWords (slotView m') (fieldPtr s j) key value := by
  unfold pairRowWords slotView at written ⊢
  dsimp only at written ⊢
  have first := (h.sub (k := j) (width := 4) (by omega) (by omega)).small
  rw [first, h.field 4 (by decide), h.field 8 (by decide), h.field 12 (by decide), h.field 16 (by decide)]
  exact written

theorem Iteration.slot (w : Iteration s input rows i n m last)
    (b : Buffers s input size) (room : n < 128) :
    pairRowWords (slotView last) (pairBase s n) (recordAt rows i) (recordAt rows (i+1)) := by
  rw [w.mem]
  have keep := b.hold_fields (j := 136 + 24*n) (len := 20) (by omega) (by omega) (by omega)
    (publishMem s m rows i n) (recordAt rows i) (recordAt rows (i+1))
  exact keep.slot (written_pair m _ _ _)

theorem Emitted.slots (em : Emitted s input rows i n m last pairs)
    (b : Buffers s input size) (wf : WellFormed rows input.bytes)
    (keep : ∀ j < 128, Held s last m' (136 + 24*j) 20) :
    PairOutputRows (s.reg 12) (slotView m') rows n (childIndices rows i rows.size) pairs.length := by
  induction em with
  | done finish =>
    rw [childIndices, if_neg (Nat.not_lt.mpr finish)]
    exact .done _
  | @step i n m mid last pairs inside present kind room accepted writes tail ih =>
    have items := (wf.record i inside).2.2
    rw [kind] at items
    rw [childIndices, if_pos inside, items.1, Nat.max_self, childIndices, if_pos present,
      Nat.max_eq_right (wf.record _ present).1, List.length_cons]
    have previous : Held s mid last (136 + 24*n) 20 :=
      tail.held b (by omega) (by omega) (by omega) (by omega)
    exact .next ((previous.trans (keep n room)).slot (writes.slot b room)) (ih keep)

end Discv5.ENRDecode.RISCV64
