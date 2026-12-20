import Proofs.Discv5DeriveKeysOctets
import Proofs.HMACSHA256.EncodedByteList
import Proofs.ARM64.ImportedZeroPad

namespace Discv5.DeriveKeys

open Arm64 (Memory)
open Crypto.ARM64.Imported (write64_cells_outside)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords)
open AES128GHASH.RV64 (octets)

abbrev Address := BitVec 64

/-- All three wrappers store count first, then capacity and payload offset. -/
def putHeader (m : Memory) (p size count : Address) : Memory :=
  ((m.write64 (p + 16#64) count).write64 p size).write64 (p + 8#64) 24

structure Header (m : Memory) (p size count : Address) : Prop where
  capacity : m.read64 p = size
  offset : m.read64 (p + 8#64) = 24
  length : m.read64 (p + 16#64) = count

theorem stored (m : Memory) (p v : Address) : (m.write64 p v).read64 p = v := by
  simpa [writeWords] using writeWords_word m p (fun _ => v) 1 0 (by decide) (by decide)

theorem read_before (m : Memory) (p q v : Address)
    (apart : ∀ i : Fin 8, 8 ≤ (p + BitVec.ofNat 64 i.val - q).toNat) :
    (m.write64 q v).read64 p = m.read64 p :=
  read64_eq_of_cells _ fun i => write64_cells_outside _ _ _ _ (apart i)

theorem putHeader_valid (m : Memory) (p size count : Address) :
    Header (putHeader m p size count) p size count := by
  have separate (i : Fin 8) : (BitVec.ofNat 64 i.val).toNat < 8 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact i.isLt
  unfold putHeader
  constructor
  · rw [read_before, stored]
    intro i
    have := separate i
    bv_omega
  · exact stored _ _ _
  · rw [read_before, read_before, stored]
    all_goals
      intro i
      have := separate i
      bv_omega

theorem putHeader_outside (m : Memory) (p size count a : Address) (outside : 24 ≤ (a - p).toNat) :
    (putHeader m p size count).cells a = m.cells a := by
  rw [putHeader, write64_cells_outside, write64_cells_outside, write64_cells_outside] <;> bv_omega

theorem Header.keep {m n : Memory} {p size count : Address}
    (h : Header m p size count)
    (same : ∀ i : Fin 24, n.cells (p + BitVec.ofNat 64 i.val) = m.cells (p + BitVec.ofNat 64 i.val)) :
    Header n p size count := by
  have word (off : Nat) (small : off ≤ 16) :
      n.read64 (p + BitVec.ofNat 64 off) = m.read64 (p + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same ⟨off + i.val, by omega⟩
  exact ⟨by simpa using (word 0 (by decide)).trans (by simpa using h.capacity),
    (word 8 (by decide)).trans h.offset, (word 16 (by decide)).trans h.length⟩

theorem Header.encode {m : Memory} {p : Address} {size count : Nat} {bytes : ByteArray}
    (h : Header m p (BitVec.ofNat 64 size) (BitVec.ofNat 64 count))
    (len : bytes.size = count) (payload : octets m (p + 24#64) count = bytes.data.toList) :
    EncodedByteList m p ⟨size, 24, bytes⟩ := by
  subst count
  refine ⟨h.capacity, h.offset, h.length, ?_⟩
  intro i
  change m.read8 (p + BitVec.ofNat 64 (24 + i.val)) = bytes[i.val]!.toBitVec
  have inOctets : i.val < (octets m (p + 24#64) bytes.size).length := by simp [octets]
  have atIndex := List.getElem_of_eq payload inOctets
  simp only [octets, List.getElem_map, List.getElem_range, Array.getElem_toList] at atIndex
  rw [getElem!_pos bytes _ i.isLt, ByteArray.getElem_eq_getElem_data,
    BitVec.ofNat_add, ← BitVec.add_assoc]
  exact congrArg UInt8.toBitVec atIndex

end Discv5.DeriveKeys
