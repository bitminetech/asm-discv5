import ImportedProofs.Discv5ENRDecode.RISCV64.PairWrite
import ImportedProofs.Discv5ENRDecode.RISCV64.PairOffsets
import ImportedProofs.Discv5ENRDecode.LockedPairGeometry

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 350000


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

def pairBase (s : CPU) (n : Nat) := s.reg 12 + BitVec.ofNat 64 (136 + 24 * n)

def putKey (m : Memory) (a : Addr) (key : Record) : Memory :=
  (m.write32 a (BitVec.ofNat 32 key.offset)).write32 (a + 4#64) (BitVec.ofNat 32 key.length)

def putKind (m : Memory) (a : Addr) (key value : Record) :=
  (putKey m a key).write32 (a + 16#64) ((rowTag value).setWidth 32)

def putValue (m : Memory) (a x y : Addr) :=
  (m.write32 (a + 8#64) (x.setWidth 32)).write32 (a + 12#64) (y.setWidth 32)

def putPair (m : Memory) (a : Addr) (key value : Record) :=
  let (x,y,_) := rowValueFields value
  putValue (putKind m a key value) a x y

def slotView (m : Memory) : SlotView := fun a ko kl vo vl tag =>
  m.read32 a = ko ∧ m.read32 (a + 4#64) = kl ∧ m.read32 (a + 8#64) = vo ∧
  m.read32 (a + 12#64) = vl ∧ m.read32 (a + 16#64) = tag

theorem skip_field (m : Memory) (p : Addr) (v : BitVec 32) (j k : Addr)
    (gap : 4 ≤ (j - k).toNat ∧ (j - k).toNat ≤ 2^64 - 4) :
    (m.write32 (p + k) v).read32 (p + j) = m.read32 (p + j) := by
  apply read32_write32_disjoint
  rw [← BitVec.sub_sub, BitVec.add_comm p j, BitVec.add_sub_cancel]
  exact gap

theorem skip_base (m : Memory) (p : Addr) (v : BitVec 32) (k : Addr)
    (gap : 4 ≤ (0#64 - k).toNat ∧ (0#64 - k).toNat ≤ 2^64 - 4) :
    (m.write32 (p + k) v).read32 p = m.read32 p := by
  simpa only [BitVec.add_zero] using skip_field m p v 0#64 k gap

theorem slot_written (m : Memory) (p : Addr) (a b c d k : BitVec 32) :
    slotView (((((m.write32 p a).write32 (p + 4#64) b).write32 (p + 16#64) k).write32
       (p + 8#64) c).write32 (p + 12#64) d) p a b c d k := by
  unfold slotView
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [skip_base _ _ _ _ (by decide), skip_base _ _ _ _ (by decide),
      skip_base _ _ _ _ (by decide), skip_base _ _ _ _ (by decide), read32_write32]
  · rw [skip_field _ _ _ _ _ (by decide), skip_field _ _ _ _ _ (by decide),
      skip_field _ _ _ _ _ (by decide), read32_write32]
  · rw [skip_field _ _ _ _ _ (by decide), read32_write32]
  · rw [read32_write32]
  · rw [skip_field _ _ _ _ _ (by decide), skip_field _ _ _ _ _ (by decide), read32_write32]

theorem written_pair (m : Memory) (p : Addr) (key value : Record) :
    pairRowWords (slotView (putPair m p key value)) p key value := by
  by_cases hk : value.kind = .bytes <;>
    simp only [pairRowWords, putPair, putValue, putKind, putKey, rowValueFields, rowTag, hk, ↓reduceIte] <;>
    exact slot_written m p _ _ _ _ _

end Discv5.ENRDecode.RISCV64
