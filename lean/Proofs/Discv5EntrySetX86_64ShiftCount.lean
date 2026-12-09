import Proofs.Discv5EntrySetX86_64CountMemory
import Proofs.Discv5EntrySetX86_64ShiftSaved

namespace Discv5.EntrySet.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in writeN_outside)
open Discv5.Copy.X86_64 (readBytes_length writeBytes_frame)
open Discv5.ENRTextDecode.X86_64 (word_read_unchanged)

set_option maxRecDepth 7000
set_option maxHeartbeats 2500000

theorem workspace_write_count {g : Grants} {s : Cpu} (entry : Entry g s) (m : Mem)
    {off : Nat} (fit : off+8 ≤ 24) (value : Address) :
    (m.writeN (frame s+BitVec.ofNat 64 off) value 8).readSize .q (countAddress s) =
      m.readSize .q (countAddress s) := by
  change (m.writeN _ value 8).readN (countAddress s) 8 = m.readN (countAddress s) 8
  apply Mem.readN_congr
  intro a ha
  rw [writeN_outside]
  intro b hb eq
  exact entry.stackApart (table s) (by simp) _ (eq.symm ▸ workspace_span entry fit b hb)
    (count_byte_table entry ha)

theorem shifted_once_count {g : Grants} {s : Cpu} (entry : Entry g s) (m : Mem)
    {j : Nat} (fit : j < capacity) :
    (shiftedOnce s m j).readSize .q (countAddress s) = m.readSize .q (countAddress s) := by
  change (shiftedOnce s m j).readN (countAddress s) 8 = m.readN (countAddress s) 8
  apply Mem.readN_congr
  intro a ha
  unfold shiftedOnce
  rw [writeN_outside]
  · rw [writeBytes_frame]
    · rw [writeN_outside]
      intro b hb eq
      have stackHit := offset_in (entry.readValid (stack s) (by simp [readRegions])) (by change b < 80; omega)
      exact entry.stackApart (table s) (by simp) _ (eq.symm ▸ stackHit) (count_byte_table entry ha)
    · intro b hb eq
      rw [readBytes_length] at hb
      exact count_slot_apart entry fit ha hb eq
  · intro b hb eq
    exact entry.stackApart (table s) (by simp) _
      (eq.symm ▸ workspace_span entry (off:=8) (by decide) b hb) (count_byte_table entry ha)

theorem shifted_count {g : Grants} {s : Cpu} (entry : Entry g s) (m : Mem)
    {j : Nat} (fit : j < capacity) (n : Nat) :
    (shifted s m j n).readSize .q (countAddress s) = m.readSize .q (countAddress s) := by
  induction n generalizing m j with
  | zero => rfl
  | succ n ih =>
    change (shifted s (shiftedOnce s m j) (j-1) n).readSize .q _ = _
    rw [ih _ (by omega),shifted_once_count entry m fit]

theorem workspace_apart (s : Cpu) {a b : Nat} (ha : a < 8) (hb : b < 8) :
    frame s+BitVec.ofNat 64 a ≠ frame s+8#64+BitVec.ofNat 64 b := by
  intro eq
  have address := congrArg (fun p : Address => p-frame s) eq
  change frame s+BitVec.ofNat 64 a-frame s = frame s+8#64+BitVec.ofNat 64 b-frame s at address
  rw [BitVec.add_assoc,BitVec.add_comm (frame s),BitVec.add_sub_cancel,
    BitVec.add_comm (frame s),BitVec.add_sub_cancel] at address
  have nat := congrArg BitVec.toNat address
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at nat
  omega

theorem shifted_workspace {g : Grants} {s : Cpu} (entry : Entry g s) (m : Mem)
    {j : Nat} (fit : j < capacity) (n : Nat) :
    (shifted s m j n).readSize .q (frame s) = m.readSize .q (frame s) := by
  induction n generalizing m j with
  | zero => rfl
  | succ n ih =>
    change (shifted s (shiftedOnce s m j) (j-1) n).readSize .q _ = _
    rw [ih _ (by omega)]
    have dest : Span (table s) (slotAddress s j) slotSize := by
      have valid := slot_valid entry fit (off:=0) (n:=slotSize) (by simp) (by decide)
      have covered := slot_subset entry fit (off:=0) (n:=slotSize) (by simp) (by decide)
      intro b hb
      apply covered
      have base : (slotPiece s j 0 slotSize).base = slotAddress s j := by
        rw [slot_base_eq,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
      rw [← base]
      exact offset_in valid hb
    have apart : ((Discv5.Copy.X86_64.writeBytes
        (m.writeN (stack s).base (sitePC s.rip 51) 8) (slotAddress s j)
        (Discv5.Copy.X86_64.readBytes m (slotAddress s (j-1)) slotSize)).writeN
          (frame s+8#64) (BitVec.ofNat 64 (j-1)) 8).readN (frame s) 8 =
      (Discv5.Copy.X86_64.writeBytes
        (m.writeN (stack s).base (sitePC s.rip 51) 8) (slotAddress s j)
        (Discv5.Copy.X86_64.readBytes m (slotAddress s (j-1)) slotSize)).readN (frame s) 8 :=
      word_read_unchanged (fun a ha b hb => by simpa using workspace_apart s ha hb)
    change (shiftedOnce s m j).readN (frame s) 8 = m.readN (frame s) 8
    unfold shiftedOnce
    rw [apart]
    simpa using workspace_after_copy entry (m:=m) (sitePC s.rip 51)
      (dst:=slotAddress s j) (bytes:=Discv5.Copy.X86_64.readBytes m (slotAddress s (j-1)) slotSize)
      (by simpa [readBytes_length] using dest) (off:=0) (by decide)

end Discv5.EntrySet.X86_64
