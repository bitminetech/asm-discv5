import Proofs.Discv5EntrySetX86_64Scan
import Proofs.Discv5EntrySetX86_64Frame

namespace Discv5.EntrySet.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in)

set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

private theorem bytes_congr (a b : Mem) (p : Address) (n : Nat)
    (same : ∀ i < n, a.read (p + BitVec.ofNat 64 i) = b.read (p + BitVec.ofNat 64 i)) :
    byteList a p n = byteList b p n := by
  unfold byteList
  apply List.map_congr_left
  intro i hi
  exact congrArg UInt8.ofBitVec (same i (List.mem_range.mp hi))

theorem count_of_stack_frame {g : Grants} {s : Cpu} {m : Mem} (entry : Entry g s)
    (outside : ∀ a, ¬(stack s).Contains a → m.read a = s.mem.read a) :
    m.readSize .q (countAddress s) = s.mem.readSize .q (countAddress s) := by
  change m.readN (countAddress s) 8 = s.mem.readN (countAddress s) 8
  apply Mem.readN_congr
  intro i hi
  apply outside
  intro onStack
  have onTable : (table s).Contains (countAddress s + BitVec.ofNat 64 i) := by
    apply offset_in (entry.readValid (table s) (by simp [readRegions]))
    change i < 8 + capacity*slotSize
    omega
  exact entry.stackApart (table s) (by simp) _ onStack onTable

/-- The search sees the original active table and key after private stack writes. -/
def table_input_of_stack_frame {g : Grants} {s : Cpu} {m : Mem} (entry : Entry g s)
    (outside : ∀ a, ¬(stack s).Contains a → m.read a = s.mem.read a) :
    TableInput s m := by
  have tableSame : ∀ a, (table s).Contains a → m.read a = s.mem.read a :=
    fun a h => outside a (fun hs => entry.stackApart (table s) (by simp) a hs h)
  have keySame : ∀ i < keyLength s, m.read ((keyLoan s).base+BitVec.ofNat 64 i) =
      s.mem.read ((keyLoan s).base+BitVec.ofNat 64 i) := by
    intro i hi
    have hit := offset_in (entry.readValid (keyLoan s) (by simp [readRegions])) hi
    exact outside _ (fun hs => entry.stackApart (keyLoan s) (by simp) _ hs hit)
  refine ⟨oldEntries s, by simp [oldEntries,entries], ?_, entry.validSlots, keySame⟩
  intro i hi
  have fit : i < capacity := by
    have h : i < count s := by simpa [oldEntries,entries] using hi
    exact Nat.lt_of_lt_of_le h entry.countBound
  have cell (off : Nat) (bound : off < slotSize) :
      m.read (slotAddress s i + BitVec.ofNat 64 off) =
        s.mem.read (slotAddress s i + BitVec.ofNat 64 off) := by
    apply tableSame
    have valid := slot_valid entry fit (off:=0) (n:=slotSize) (by simp) (by decide)
    have cover := slot_subset entry fit (off:=0) (n:=slotSize) (by simp) (by decide)
    apply cover
    have base : (slotPiece s i 0 slotSize).base = slotAddress s i := by
      rw [slot_base_eq,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
    rw [← base]
    exact offset_in valid bound
  have active : readSlot s s.mem i ∈ oldEntries s := by
    unfold oldEntries entries
    apply List.mem_map.mpr
    refine ⟨i, List.mem_range.mpr ?_, rfl⟩
    simpa [oldEntries,entries] using hi
  have valid := entry.validSlots _ active
  have header0 : slotByte s m i 0 = slotByte s s.mem i 0 := by
    unfold slotByte
    rw [cell 0 (by decide)]
  have header1 : slotByte s m i 1 = slotByte s s.mem i 1 := by
    unfold slotByte
    rw [cell 1 (by decide)]
  have keyBound : (slotByte s s.mem i 0).toNat ≤ 16 := by
    simpa [Discv5.EntrySet.Entry.Valid,readSlot,byteList] using valid.2.1
  have valueBound : (slotByte s s.mem i 1).toNat ≤ 64 := by
    simpa [Discv5.EntrySet.Entry.Valid,readSlot,byteList] using valid.2.2
  have keys : byteList m (slotAddress s i + BitVec.ofNat 64 keyOffset) (slotByte s s.mem i 0).toNat =
      byteList s.mem (slotAddress s i + BitVec.ofNat 64 keyOffset) (slotByte s s.mem i 0).toNat := by
    apply bytes_congr
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact cell (keyOffset+j) (by change 8+j < 96; omega)
  have values : byteList m (slotAddress s i + BitVec.ofNat 64 valueOffset) (slotByte s s.mem i 1).toNat =
      byteList s.mem (slotAddress s i + BitVec.ofNat 64 valueOffset) (slotByte s s.mem i 1).toNat := by
    apply bytes_congr
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact cell (valueOffset+j) (by change 24+j < 96; omega)
  simp only [oldEntries,entries,List.getElem_map,List.getElem_range,readSlot,header0,header1,keys,values]

end Discv5.EntrySet.X86_64
