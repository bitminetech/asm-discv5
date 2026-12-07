import Proofs.Discv5NodeRemoveX86_64Run
import Proofs.Discv5NodeRemoveARM64Layout

namespace Discv5.Model.NodeRemove.X86_64
open X86 Discv5.Baseline
open Discv5.Reference.NodeCount (Slot slotSize slots slotAddress)
open Discv5.Reference.NodeRemove (scan scan_congr qualifies)
open Discv5.Model.NodeRemove.ARM64 (linearAddress slotInside byteDistinct separate)

theorem Preserves.scratch_same {s t : Cpu} (frame : Preserves s t) : scratch t = scratch s :=
  congrArg (fun c => c.regs.rdi) frame

theorem Preserves.removed_same {s t : Cpu} (frame : Preserves s t) : removed t = removed s :=
  congrArg (fun c => c.regs.rsi) frame

theorem write_byte (m : Mem) (a : Address) (v : BitVec 8) :
    m.writeSize .b a (v.zeroExtend 64) = m.write a v := by
  simp [Mem.writeSize, Mem.writeN, Size.bytes, BitVec.zeroExtend,
    BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 64)]

theorem readWord_writeByte_outside (m : Mem) (read write : Address) (v : BitVec 8)
    (disjoint : ∀ j < 8, read + BitVec.ofNat 64 j ≠ write) :
    (m.write write v).readSize .q read = m.readSize .q read :=
  Mem.readN_congr _ _ _ 8 (fun j hj => Mem.read_write_ne m write _ v (disjoint j hj))

theorem readWord_writeWord_outside (m : Mem) (read write value : Address)
    (disjoint : ∀ i < 8, ∀ j < 8, write + BitVec.ofNat 64 j ≠ read + BitVec.ofNat 64 i) :
    (m.writeSize .q write value).readSize .q read = m.readSize .q read :=
  Mem.readN_congr _ _ _ 8 (fun i hi => writeN_frame m write _ value 8 (disjoint i hi))

theorem regionByte (r : Region) (valid : r.Valid) {i : Nat} (inside : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  change r.base.toNat + r.size ≤ 2^64 at valid
  change r.base.toNat ≤ _ ∧ _ < r.base.toNat + r.size
  rw [linearAddress _ _ (by omega)]
  omega

theorem codeByte {base : Address} (valid : (codeExtent base).Valid)
    (site : Fin 31) {i : Nat} (within : i < (instructionAt site).len) :
    (codeExtent base).Contains (sitePC base site + BitVec.ofNat 64 i) := by
  have bounds : ∀ site : Fin 31, offsets[site.val]! + (instructionAt site).len ≤ 115 := by
    decide +kernel
  unfold sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply regionByte _ valid
  change offsets[site.val]! + i < 115
  have := bounds site
  omega

theorem clear_scan_unchanged {s : Cpu} {table : Address} {index : Nat}
    (valid : (tableExtent table).Valid) (inside : index < slots)
    (selected : removed s = slotAddress table index)
    (member : initialMarker s = 1#8) (bucket : BitVec 8) :
    scan (slotAt (clear s) table) bucket slots = scan (slotAt s.mem table) bucket slots := by
  have label (i : Nat) (hi : i < slots) :
      (slotAt (clear s) table i).bucket = (slotAt s.mem table i).bucket := by
    change (s.mem.write (removed s + 104#64) 0).read (slotAddress table i + 105#64) = _
    apply Mem.read_write_ne
    rw [selected]
    exact byteDistinct valid hi inside (by decide) (by decide) (by decide)
  have age (i : Nat) (hi : i < slots) :
      (slotAt (clear s) table i).added = (slotAt s.mem table i).added := by
    change (s.mem.write (removed s + 104#64) 0).readSize .q (slotAddress table i + 120#64) = _
    apply readWord_writeByte_outside
    intro j hj
    rw [selected, BitVec.add_assoc, show 120#64 = BitVec.ofNat 64 120 from rfl, ← BitVec.ofNat_add]
    exact byteDistinct valid hi inside (by unfold slotSize; omega) (by decide) (by omega)
  apply scan_congr _ age
  intro i hi
  unfold qualifies
  rw [label i hi]
  change (((s.mem.write (removed s + 104#64) 0).read (slotAddress table i + 104#64) == 2#8) &&
    ((slotAt s.mem table i).bucket == bucket)) =
    ((s.mem.read (slotAddress table i + 104#64) == 2#8) && ((slotAt s.mem table i).bucket == bucket))
  by_cases same : slotAddress table i + 104#64 = removed s + 104#64
  · rw [same, Mem.read_write_same, show s.mem.read (removed s + 104#64) = 1#8 from member]
    rfl
  · rw [Mem.read_write_ne _ _ _ _ same]

end Discv5.Model.NodeRemove.X86_64
