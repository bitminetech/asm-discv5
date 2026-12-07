import Proofs.Discv5LocalRecordARM64Restore

namespace Discv5.LocalRecord.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in pushed savedBytes saved_length wordBytes write64_bytes)
open Discv5.Action.ARM64 (group_span)
open Discv5.Copy.ARM64 (Within readBytes_length writeBytes_outside)

set_option Elab.async false
set_option maxRecDepth 6500

theorem source_length (s : State) : (sourceBytes s).length = originSize s :=
  readBytes_length _ _ _

def recordMemory (s : State) (m : Memory) : Memory :=
  ((m.write64 (bufferRoot s + 8#64) 24#64).write64 (bufferRoot s + 16#64)
    (s.mem.read64 (lengthField s))).writeBytes (payload s).base (sourceBytes s)

set_option maxHeartbeats 1200000 in
theorem staged_record (s : State) :
    (copyArgs s).mem.writeBytes (payload s).base (sourceBytes s) = recordMemory s (spilled s) := by
  change ((pushed s 6).mem.write64 (bufferRoot s + 8#64) 24#64 |>.write64
    (bufferRoot s + 16#64) (s.mem.read64 (lengthField s)) |>.writeBytes (payload s).base (sourceBytes s)) =
      recordMemory s (spilled s)
  rw [pushed_mem]
  rfl

private theorem write_cell {m n : Memory} (p a : Address) (v : BitVec 8)
    (same : m.cells p = n.cells p) : (m.write8 a v).cells p = (n.write8 a v).cells p := by
  by_cases eq : p = a
  · subst a
    simp only [Memory.write8, Memory.rawPerm, same]
  · simp only [Memory.write8, if_neg eq, same]

private theorem bytes_cell {m n : Memory} (p a : Address) (bytes : List (BitVec 8))
    (same : m.cells p = n.cells p) : (m.writeBytes a bytes).cells p = (n.writeBytes a bytes).cells p := by
  induction bytes generalizing m n a with
  | nil => exact same
  | cons b tail ih => exact ih (a := a + 1#64) (write_cell p a b same)

theorem recorded_outside {s : State} (entry : Entry s) (fits : Fits s) {m : Memory} {p : Address}
    (outside : ¬(bufferLoan s).Contains p) : (recordMemory s m).cells p = m.cells p := by
  unfold recordMemory
  rw [writeBytes_outside, write64_bytes, writeBytes_outside, write64_bytes, writeBytes_outside]
  · rintro ⟨i, hi, rfl⟩
    exact outside (group_span entry.bufferValid (offset := 8) (width := 8) (by
      change _ ≤ bufferSize s
      have h : 24 + originSize s ≤ bufferSize s := fits
      omega) i hi)
  · rintro ⟨i, hi, rfl⟩
    exact outside (group_span entry.bufferValid (offset := 16) (width := 8) (by
      change _ ≤ bufferSize s
      have h : 24 + originSize s ≤ bufferSize s := fits
      omega) i hi)
  · intro hit
    rw [source_length] at hit
    exact outside (payload_inside entry fits hit)

theorem recorded_stack {s : State} (entry : Entry s) (fits : Fits s) :
    StackPreserved s (recordMemory s (spilled s)) := by
  intro p stackHit
  exact recorded_outside entry fits (fun buf => entry.stackApart (bufferLoan s) (by simp) p buf stackHit)

theorem record_bytes {s : State} (entry : Entry s) {p : Address} (outside : ¬(stack s).Contains p) :
    (recordMemory s (spilled s)).cells p = (publishedMemory s (sourceBytes s)).cells p := by
  have count : BitVec.ofNat 64 (sourceBytes s).length = s.mem.read64 (lengthField s) := by
    rw [source_length]
    change BitVec.ofNat 64 (s.mem.read64 (lengthField s)).toNat = _
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  unfold recordMemory publishedMemory
  rw [count, write64_bytes, write64_bytes, write64_bytes, write64_bytes]
  apply bytes_cell
  apply bytes_cell
  apply bytes_cell
  exact stack_prefix_outside entry (by rw [saved_length]; decide) outside

theorem result_for {s t : State} (plain : ResultFor s t (copyRecord (bufferSize s) (sourceBytes s))) :
    Result s t :=
  ⟨plain, fun _ encoded => source_eq_ethlib encoded ▸ plain⟩

theorem success_result {s t : State} (entry : Entry s) (fits : Fits s) (ok : t.readReg64 .x0 = 0)
    (mem : t.mem = recordMemory s (spilled s)) : Result s t := by
  apply result_for
  unfold copyRecord
  rw [source_length, if_pos fits]
  exact ⟨ok, fun addr frame => by rw [mem]; exact record_bytes entry frame⟩

theorem short_result {s t : State} (entry : Entry s) (fits : ¬Fits s) (code : t.readReg64 .x0 = 1)
    (mem : t.mem = spilled s) : Result s t := by
  apply result_for
  unfold copyRecord
  rw [source_length, if_neg fits]
  exact ⟨code, fun _ frame => by rw [mem]; exact stack_prefix_outside entry (by rw [saved_length]; decide) frame⟩

end Discv5.LocalRecord.ARM64
