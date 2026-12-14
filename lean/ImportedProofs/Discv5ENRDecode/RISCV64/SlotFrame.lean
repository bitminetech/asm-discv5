import ImportedProofs.Discv5ENRDecode.RISCV64.PairWords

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

open Portable (SlotView pairRowWords rowValueFields listHeaderSize truncateWord)
open Crypto.ARM64.Imported (read32_write32 read32_write32_disjoint write32_cells_outside
  caller_outside_delta caller_region_write entry_read64_cells)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

variable {n i : Nat} {value : Record} {m m' : Memory}

def pairSlot (s : CPU) (n : Nat) := regionSlice (outputBuffer s) (136 + 24 * n) 24

def SlotFrame (s : CPU) (n : Nat) (m m' : Memory) : Prop :=
  ∀ a, ¬(pairSlot s n).Contains a → m'.cells a = m.cells a

theorem SlotFrame.trans {last : Memory} (f : SlotFrame s n m m') (g : SlotFrame s n m' last) :
    SlotFrame s n m last := fun a h => (g a h).trans (f a h)

theorem Buffers.slot_valid (b : Buffers s input size) (small : n < 128) :
    (pairSlot s n).Valid :=
  regionSlice_valid _ _ _ b.output.valid (by change 136 + 24 * n + 24 ≤ 3208; omega)

theorem Buffers.slot_inside (b : Buffers s input size) (small : n < 128) :
    ∀ a, (pairSlot s n).Contains a → (outputBuffer s).Contains a :=
  regionSlice_inside _ _ _ b.output.valid (by change 136 + 24 * n + 24 ≤ 3208; omega)

theorem SlotFrame.output (f : SlotFrame s n u.mem v.mem) (b : Buffers s input size) (small : n < 128) :
    WritesOutput s u v := fun a away => f a (fun hit => away (b.slot_inside small _ hit))

theorem Buffers.write_field (b : Buffers s input size) (small : n < 128)
    (d : Nat) (fits : d + 4 ≤ 24) (align : d % 4 = 0) (perm : SamePermission s u) :
    (Access.write (pairBase s n + BitVec.ofNat 64 d) .word).permitted u.mem = true := by
  have w := caller_region_write _ _ (b.slot_valid small)
    (fun a inside => b.output.writes _ (b.slot_inside small a inside)) d 4 fits
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  constructor
  · have aligned := b.arguments 12 (by decide)
    rw [pairBase, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · have stable (a : Addr) (k : Nat) : u.mem.canWrite a k = s.mem.canWrite a k := by
      induction k generalizing a with
      | zero => rfl
      | succ k ih =>
        simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm] at ih ⊢
        rw [ih, perm]
    rw [stable]
    exact w

theorem Buffers.field_frame (b : Buffers s input size) (small : n < 128)
    (d : Nat) (fit : d + 4 ≤ 24) (m : Memory) (x : BitVec 32) :
    SlotFrame s n m (m.write32 (pairBase s n + BitVec.ofNat 64 d) x) := by
  intro p away
  have sep := caller_outside_delta _ (regionSlice_valid _ d 4 (b.slot_valid small) fit) p
    fun hit => away (regionSlice_inside _ d 4 (b.slot_valid small) fit p hit)
  exact write32_cells_outside _ _ _ _ sep

theorem Buffers.key_frame (b : Buffers s input size) (small : n < 128) (m : Memory) (key : Record) :
    SlotFrame s n m (putKey m (pairBase s n) key) := by
  have f := b.field_frame small 0 (by decide) m (BitVec.ofNat 32 key.offset)
  rw [BitVec.add_zero] at f
  exact f.trans (b.field_frame small 4 (by decide) _ _)

theorem Buffers.kind_frame (b : Buffers s input size) (small : n < 128) (m : Memory) (key value : Record) :
    SlotFrame s n m (putKind m (pairBase s n) key value) :=
  (b.key_frame small m key).trans (b.field_frame small 16 (by decide) _ _)

theorem Buffers.value_frame (b : Buffers s input size) (small : n < 128) (m : Memory) (x y : Addr) :
    SlotFrame s n m (putValue m (pairBase s n) x y) :=
  (b.field_frame small 8 (by decide) m (x.setWidth 32)).trans (b.field_frame small 12 (by decide) _ _)

theorem Buffers.pair_frame (b : Buffers s input size) (small : n < 128) (m : Memory) (key value : Record) :
    SlotFrame s n m (putPair m (pairBase s n) key value) := by
  unfold putPair
  cases rowValueFields value
  exact (b.kind_frame small m key value).trans (b.value_frame small _ _ _)

end Discv5.ENRDecode.RISCV64
