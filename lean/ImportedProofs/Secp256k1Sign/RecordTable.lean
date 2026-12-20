import ImportedProofs.Secp256k1Sign.RecordSigner
import Proofs.HMACSHA256.ARM64Memory

namespace Discv5.RecordBuild
open Arm64 (Memory)
open EntrySet (Entry keyOffset valueOffset)
open AES128GHASH.RV64 (octets)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

open Discv5.Baseline (Address)

def location (base : Address) (i : Nat) := base + BitVec.ofNat 64 (slot i)

structure TableSlot (m : Memory) (p : Address) (e : Entry) : Prop where
  keyLen : (m.read8 p).toNat = e.key.length
  valueLen : (m.read8 (p + 1)).toNat = e.value.length
  key : octets m (p + 8) e.key.length = e.key
  value : octets m (p + 24) e.value.length = e.value

/-- Active records only. The padding, inactive slots and private scalar remain
    independent between executions. -/
structure StateInput (m : Memory) (base : Address) (x : Input) (sk : Vector UInt8 32) : Prop where
  valid : x.Valid
  secret : octets m base 32 = sk.toList
  sequence : m.read64 (base + 104) = x.seq.toBitVec
  count : (m.read64 (base + 496)).toNat = x.entries.length
  entries : ∀ i (within : i < x.entries.length), TableSlot m (location base i) x.entries[i]

def StateKept (m n : Memory) (base : Address) :=
  ∀ i < 2096, n.cells (base + BitVec.ofNat 64 i) = m.cells (base + BitVec.ofNat 64 i)

variable {m n : Memory} {base : Address} {x : Input} {sk : Vector UInt8 32}

theorem StateKept.trans {o : Memory} (a : StateKept m n base) (b : StateKept n o base) :
    StateKept m o base := fun i h => (b i h).trans (a i h)

theorem StateKept.octets (same : StateKept m n base) (i size : Nat) (fit : i + size ≤ 2096) :
    octets n (base + BitVec.ofNat 64 i) size = octets m (base + BitVec.ofNat 64 i) size := by
  unfold AES128GHASH.RV64.octets
  apply List.map_congr_left
  intro j mem
  have h := List.mem_range.mp mem
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ (same _ (by omega)))

theorem StateKept.word (same : StateKept m n base) (i : Nat) (fit : i + 8 ≤ 2096) :
    n.read64 (base + BitVec.ofNat 64 i) = m.read64 (base + BitVec.ofNat 64 i) := by
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact same _ (by omega)

theorem StateInput.keep (input : StateInput m base x sk) (same : StateKept m n base) :
    StateInput n base x sk := by
  refine ⟨input.valid,?_,(same.word 104 (by decide)).trans input.sequence,
    (congrArg BitVec.toNat (same.word 496 (by decide))).trans input.count,?_⟩
  · simpa using (same.octets 0 32 (by decide)).trans (by simpa using input.secret : octets m
      (base + BitVec.ofNat 64 0) 32 = sk.toList)
  intro i within
  have data := input.entries i within
  have it := iteration x input.valid i within
  have bound : slot i + 96 ≤ 2040 := it.next.1 ▸ it.next.2
  have k := it.keyLength.2
  have v := it.valueLength
  have first : n.read8 (location base i) = m.read8 (location base i) :=
    Crypto.ARM64.Imported.read8_of_cell _ (same (slot i) (by omega))
  have next : n.read8 (location base i + 1) = m.read8 (location base i + 1) := by
    unfold location
    rw [BitVec.add_assoc, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    exact Crypto.ARM64.Imported.read8_of_cell _ (same _ (by omega))
  have block (off len : Nat) (limit : off + len ≤ 96) :
      octets n (location base i + BitVec.ofNat 64 off) len =
        octets m (location base i + BitVec.ofNat 64 off) len := by
    unfold location
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same.octets _ _ (by omega)
  exact ⟨(congrArg BitVec.toNat first).trans data.keyLen,
    (congrArg BitVec.toNat next).trans data.valueLen,
    (block 8 x.entries[i].key.length (by omega)).trans data.key,
    (block 24 x.entries[i].value.length (by omega)).trans data.value⟩

theorem location_step (base : Address) (i : Nat) :
    location base (i + 1) = location base i + 96 := by
  simp only [location,slot,EntrySet.slotSize,Nat.mul_add,Nat.mul_one,← Nat.add_assoc,
    BitVec.ofNat_add,BitVec.add_assoc]
  rfl

end Discv5.RecordBuild
