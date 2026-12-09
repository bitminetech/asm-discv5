import Proofs.Discv5EntrySetX86_64ReplaceRun
import Proofs.Discv5EntrySetX86_64Shift

namespace Discv5.EntrySet.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in writeN_outside)
open Discv5.Copy.X86_64 (writeBytes_frame readBytes_length)

set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

theorem saved_link_apart {g : Grants} {s : Cpu} (entry : Entry g s)
    {i a b : Nat} (hi : i < 6) (ha : a < 8) (hb : b < 8) :
    saveAddress s i + BitVec.ofNat 64 a ≠ (stack s).base + BitVec.ofNat 64 b := by
  have lower := entry.stackLower
  have upper := entry.stackUpper
  intro same
  have address := congrArg BitVec.toNat same
  simp only [saveAddress,stack,BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at address
  omega

theorem payload_in_table {g : Grants} {s : Cpu} (entry : Entry g s) {i : Nat}
    (fit : i < capacity) (key : Bool) :
    Span (table s) (slotAddress s i+BitVec.ofNat 64 (writeIndex key)) (inputRegion s key).size := by
  have bound : writeIndex key+(inputRegion s key).size ≤ slotSize := by
    cases key
    · have len := entry.values
      change valueLength s ≤ 64 at len
      change 24 + valueLength s ≤ 96
      omega
    · have len := entry.keys.2
      change keyLength s ≤ 16 at len
      change 8 + keyLength s ≤ 96
      omega
  have off : writeIndex key < slotSize := by cases key <;> decide
  have covered := slot_subset entry fit bound off
  have valid := slot_valid entry fit bound off
  intro j hj
  apply covered
  rw [← slot_base_eq]
  exact offset_in valid hj

theorem sample_write_saved {g : Grants} {s : Cpu} (entry : Entry g s) {m : Mem} {i k : Nat}
    (fit : i < capacity) (key : Bool) (hk : k < 6) :
    (sampleWrite s m i key).readN (saveAddress s k) 8 = m.readN (saveAddress s k) 8 := by
  apply Mem.readN_congr
  intro a ha
  unfold sampleWrite
  rw [writeBytes_frame]
  · rw [writeN_outside]
    intro b hb eq
    exact saved_link_apart entry hk ha hb eq
  · intro b hb eq
    rw [readBytes_length] at hb
    have hit := payload_in_table entry fit key b hb
    exact entry.stackApart (table s) (by simp) _ (sp_saved entry hk ha) (eq.symm ▸ hit)

theorem length_write_saved {g : Grants} {s : Cpu} (entry : Entry g s) {m : Mem} {i k : Nat}
    (fit : i < capacity) (hk : k < 6) :
    (lengthWritten s i m).readN (saveAddress s k) 8 = m.readN (saveAddress s k) 8 := by
  apply Mem.readN_congr
  intro a ha
  have tableByte (off : Nat) (bound : off < 2) :
      (table s).Contains (slotAddress s i+BitVec.ofNat 64 off) := by
    have valid := slot_valid entry fit (off:=0) (n:=2) (by decide) (by decide)
    have covered := slot_subset entry fit (off:=0) (n:=2) (by decide) (by decide)
    apply covered
    have base : (slotPiece s i 0 2).base = slotAddress s i := by
      rw [slot_base_eq,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
    rw [← base]
    exact offset_in valid bound
  have separated (off : Nat) (bound : off < 2) :
      saveAddress s k+BitVec.ofNat 64 a ≠ slotAddress s i+BitVec.ofNat 64 off := by
    intro eq
    exact entry.stackApart (table s) (by simp) _ (sp_saved entry hk ha) (eq.symm ▸ tableByte off bound)
  unfold lengthWritten
  change (((m.writeN (frame s+16#64) (slotAddress s i) 8).writeN (slotAddress s i)
    (Value.trunc .b s.regs.rdx) 1).writeN (slotAddress s i+1#64) (Value.trunc .b s.regs.r8) 1).read _ = _
  rw [writeN_outside]
  · rw [writeN_outside]
    · rw [writeN_outside]
      intro b hb eq
      exact workspace_saved_apart entry (off:=16) (by decide) hk ha hb eq
    · intro b hb eq
      have z : b = 0 := by omega
      subst b
      exact separated 0 (by decide) (by simpa using eq)
  · intro b hb eq
    have z : b = 0 := by omega
    subst b
    exact separated 1 (by decide) (by simpa using eq)

theorem return_word_of_frame {g : Grants} {s : Cpu} {m : Mem} (entry : Entry g s)
    (datum : DataFrame s m) : m.readSize .q s.regs.rsp = continuation s := by
  change m.readN s.regs.rsp 8 = s.mem.readN s.regs.rsp 8
  apply Mem.readN_congr
  intro i hi
  have hit : (returnSlot s).Contains (s.regs.rsp+BitVec.ofNat 64 i) :=
    offset_in (entry.readValid (returnSlot s) (by simp [readRegions])) hi
  exact datum.exterior _ (fun hs => entry.stackApart (returnSlot s) (by simp) _ hs hit)
    (fun ht => entry.tableApart (returnSlot s) (by simp) _ ht hit)

end Discv5.EntrySet.X86_64
