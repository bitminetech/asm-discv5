import Proofs.Discv5EntrySetX86_64SavedMemory
import Proofs.Discv5EntrySetX86_64ShiftRun

namespace Discv5.EntrySet.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in writeN_outside)
open Discv5.Copy.X86_64 (readBytes_length writeBytes_frame)
open Discv5.ENRTextDecode.X86_64 (word_read_unchanged)

set_option maxRecDepth 7000
set_option maxHeartbeats 2500000

theorem shifted_once_saved {g : Grants} {s : Cpu} (entry : Entry g s) (m : Mem)
    {j k : Nat} (fit : j < capacity) (hk : k < 6) :
    (shiftedOnce s m j).readN (saveAddress s k) 8 = m.readN (saveAddress s k) 8 := by
  apply Mem.readN_congr
  intro a ha
  have dest : Span (table s) (slotAddress s j) slotSize := by
    have valid := slot_valid entry fit (off:=0) (n:=slotSize) (by simp) (by decide)
    have covered := slot_subset entry fit (off:=0) (n:=slotSize) (by simp) (by decide)
    intro b hb
    apply covered
    have base : (slotPiece s j 0 slotSize).base = slotAddress s j := by
      rw [slot_base_eq,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
    rw [← base]
    exact offset_in valid hb
  unfold shiftedOnce
  rw [writeN_outside]
  · rw [writeBytes_frame]
    · rw [writeN_outside]
      intro b hb eq
      exact saved_link_apart entry hk ha hb eq
    · intro b hb eq
      rw [readBytes_length] at hb
      exact entry.stackApart (table s) (by simp) _ (sp_saved entry hk ha) (eq.symm ▸ dest b hb)
  · intro b hb eq
    exact workspace_saved_apart entry (off:=8) (by decide) hk ha hb eq

theorem shifted_saved {g : Grants} {s : Cpu} (entry : Entry g s) (m : Mem)
    {j k : Nat} (fit : j < capacity) (hk : k < 6) (n : Nat) :
    (shifted s m j n).readN (saveAddress s k) 8 = m.readN (saveAddress s k) 8 := by
  induction n generalizing m j with
  | zero => rfl
  | succ n ih =>
    change (shifted s (shiftedOnce s m j) (j-1) n).readN _ 8 = _
    rw [ih _ (by omega),shifted_once_saved entry m fit hk]

theorem count_committed_saved {g : Grants} {s v : Cpu} (entry : Entry g s)
    (args : LiveArguments s v) {k : Nat} (hk : k < 6) :
    (countCommitted s v).mem.readN (saveAddress s k) 8 = v.mem.readN (saveAddress s k) 8 := by
  apply Mem.readN_congr
  intro a ha
  have countSpan : Span (table s) (countAddress s) 8 := by
    intro b hb
    exact offset_in (entry.readValid (table s) (by simp [readRegions])) (by
      change b < 8+capacity*slotSize
      omega)
  change ((v.mem.writeN (v.regs.rsp+0#64) _ 8).writeN (countAddress s) _ 8).read _ = _
  rw [writeN_outside]
  · rw [writeN_outside]
    intro b hb eq
    rw [args.sp,BitVec.add_zero] at eq
    exact workspace_saved_apart entry (off:=0) (by decide) hk ha hb (by simpa using eq)
  · intro b hb eq
    exact entry.stackApart (table s) (by simp) _ (sp_saved entry hk ha) (eq.symm ▸ countSpan b hb)

end Discv5.EntrySet.X86_64
