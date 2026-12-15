import ImportedProofs.Discv5ENRDecode.RISCV64.Emitted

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

def Held (s : CPU) (m m' : Memory) (j len : Nat) :=
  ∀ d, j ≤ d → d < j + len → m'.cells (fieldPtr s d) = m.cells (fieldPtr s d)

theorem Held.trans (h : Held s m m' j len) (g : Held s m' m'' j len) : Held s m m'' j len :=
  fun a l r => (g a l r).trans (h a l r)

theorem Held.sub (h : Held s m m' j len) (left : j ≤ k) (right : k + width ≤ j + len) :
    Held s m m' k width := fun a l r => h a (by omega) (by omega)

theorem field_shift (s : CPU) (j i : Nat) : fieldPtr s j + BitVec.ofNat 64 i = fieldPtr s (j + i) := by
  rw [fieldPtr, fieldPtr, BitVec.add_assoc, BitVec.ofNat_add]

theorem Held.word (h : Held s m m' j 8) :
    m'.read64 (fieldPtr s j) = m.read64 (fieldPtr s j) := by
  apply entry_read64_cells
  intro i hi
  rw [field_shift]
  exact h _ (by omega) (by omega)

theorem Held.small (h : Held s m m' j 4) :
    m'.read32 (fieldPtr s j) = m.read32 (fieldPtr s j) := by
  apply read32_of_cells
  intro i
  rw [field_shift]
  exact h _ (by omega) (by omega)

theorem Buffers.output_delta (b : Buffers s input size) (d : Nat) (fit : d < 3208) :
    (fieldPtr s d).toNat = (s.reg 12).toNat + d := by
  have valid : (s.reg 12).toNat + 3208 ≤ 2^64 := b.output.valid
  rw [fieldPtr, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem Buffers.apart (b : Buffers s input size) (fit : j + len ≤ 3208)
    (atSlot : k + width ≤ 3208) (sep : j + len ≤ k ∨ k + width ≤ j)
    (d : Nat) (low : j ≤ d) (high : d < j+len) :
    ¬(regionSlice (outputBuffer s) k width).Contains (fieldPtr s d) := by
  change ¬((fieldPtr s k).toNat ≤ (fieldPtr s d).toNat ∧
    (fieldPtr s d).toNat < (fieldPtr s k).toNat + width)
  by_cases z : width = 0
  · omega
  rw [b.output_delta k (by omega), b.output_delta d (by omega)]
  omega

theorem Buffers.hold_word (b : Buffers s input size) (fit : j + len ≤ 3208)
    (atSlot : k + 8 ≤ 3208) (sep : j + len ≤ k ∨ k + 8 ≤ j) (m : Memory) (x : Addr) :
    Held s m (m.write64 (fieldPtr s k) x) j len := by
  intro d low high
  exact write64_cells_outside _ _ _ _ (caller_outside_delta _
    (regionSlice_valid _ k 8 b.output.valid atSlot) _ (b.apart fit atSlot sep d low high))

theorem Buffers.hold_move (b : Buffers s input size) (fit : j + len ≤ 3208)
    (atSlot : k + width ≤ 3208) (sep : j + len ≤ k ∨ k + width ≤ j) (m : Memory) (src : Addr) :
    Held s m (moved m src (fieldPtr s k) width) j len :=
  fun d low high => moved_outside _ (b.apart fit atSlot sep d low high)

theorem Buffers.hold_pair (b : Buffers s input size) (fit : j + len ≤ 3208)
    (room : n < 128) (sep : j + len ≤ 136 + 24*n ∨ 136 + 24*n + 24 ≤ j)
    (m : Memory) (key value : Record) : Held s m (putPair m (pairBase s n) key value) j len :=
  fun d low high => b.pair_frame room m key value _
    (b.apart fit (k := 136 + 24*n) (width := 24) (by omega) sep d low high)

theorem Buffers.hold_local (b : Buffers s input size) (fit : j + len ≤ 3208)
    (slot : Nat) (localFit : slot + 8 ≤ 128) (m : Memory) (x : Addr) :
    Held s m (m.write64 (frameBase s + BitVec.ofNat 64 slot) x) j len := by
  intro d low high
  have within := caller_region_contains_offset _ b.output.valid d (by change d < 3208; omega)
  exact b.local_outside localFit m x _ (fun h => b.outputStack _ ⟨within,h⟩)

end Discv5.ENRDecode.RISCV64
