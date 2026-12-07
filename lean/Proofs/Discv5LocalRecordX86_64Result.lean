import Proofs.Discv5LocalRecordX86_64Child
import Requirements.Discv5LocalRecordX86_64

namespace Discv5.LocalRecord.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spills spillAddress spillRegister writeN_outside read_word_unchanged offset_in)
open Discv5.Copy.X86_64 (writeBytes_frame readBytes_length)

set_option Elab.async false
set_option maxRecDepth 8500
set_option maxHeartbeats 1500000

theorem source_length (s : Cpu) : (sourceBytes s).length = originSize s :=
  readBytes_length _ _ _

theorem payload_in_buffer {g : Grants} {s : Cpu} (entry : Entry g s) (fits : Fits s) {i : Nat}
    (within : i < (sourceBytes s).length) :
    (bufferLoan s).Contains ((payload s).base + BitVec.ofNat 64 i) := by
  rw [source_length] at within
  exact payload_subset entry fits _ (offset_in (payload_valid entry fits) within)

theorem copied_frame {g : Grants} {s : Cpu} (entry : Entry g s) (fits : Fits s) :
    AuthorityFrame s (copiedState s).mem := by
  rw [copied_memory entry fits]
  intro a stackOff bufferOff
  rw [writeBytes_frame]
  · exact (payload_frames entry fits).2.2 a stackOff bufferOff
  · intro i hi same
    exact bufferOff (same.symm ▸ payload_in_buffer entry fits hi)

theorem copy_stack_saved {g : Grants} {s : Cpu} (entry : Entry g s) (fits : Fits s) {i : Nat} (hi : i < 6) :
    (copiedState s).mem.readSize .q (spillAddress s (i + 1)) = s.regs.get (spillRegister i) := by
  rw [← saved_spill entry 6 (by decide) hi]
  apply read_word_unchanged
  intro j hj
  let a := spillAddress s (i + 1) + BitVec.ofNat 64 j
  have stackHit : (stack s).Contains a := spill_span entry (by omega) (by omega) j hj
  have out : ¬(bufferLoan s).Contains a := fun h => entry.stackApart _ (by simp) a h stackHit
  have room : 24 + originSize s ≤ bufferSize s := fits
  rw [copied_memory entry fits]
  have skip (k : Nat) (hk : k < (sourceBytes s).length) : a ≠ (payload s).base + BitVec.ofNat 64 k := by
    intro eq
    exact out (eq.symm ▸ payload_in_buffer entry fits hk)
  rw [writeBytes_frame (copyEntryState s).mem (payload s).base a (sourceBytes s) skip]
  change ((spills s 6).writeSize .q (bufferRoot s + 8#64) 24 |>.writeSize .q
    (bufferRoot s + 16#64) (lengthWord s) |>.writeSize .q (spillAddress s 8) (copyResume s)).read a =
      (spills s 6).read a
  unfold Mem.writeSize
  rw [writeN_outside, writeN_outside, writeN_outside]
  · intro k hk eq
    exact out (eq ▸ group_span entry.bufferValid (off := 8) (n := 8) (by change _ ≤ bufferSize s; omega) k hk)
  · intro k hk eq
    exact out (eq ▸ group_span entry.bufferValid (off := 16) (n := 8) (by change _ ≤ bufferSize s; omega) k hk)
  · intro k hk eq
    exact separate_spills entry (by omega : i + 1 ≤ 8) (by decide : 8 ≤ 8) (by omega) j hj k hk eq

private theorem write_same_cell {m n : Mem} (a p : Address) (b : BitVec 8) (same : m.read a = n.read a) :
    (m.write p b).read a = (n.write p b).read a := by
  by_cases eq : a = p
  · subst p
    rw [Mem.read_write_same, Mem.read_write_same]
  · rw [Mem.read_write_ne _ _ _ _ eq, Mem.read_write_ne _ _ _ _ eq, same]

private theorem writeN_same_cell {m n : Mem} (a p v : Address) (w : Nat) (same : m.read a = n.read a) :
    (m.writeN p v w).read a = (n.writeN p v w).read a := by
  induction w generalizing m n p v with
  | zero => exact same
  | succ w ih => exact ih (p + 1) (v >>> 8) (write_same_cell a p _ same)

private theorem bytes_same_cell {m n : Mem} (a p : Address) (bytes : List (BitVec 8)) (same : m.read a = n.read a) :
    (Discv5.Copy.X86_64.writeBytes m p bytes).read a = (Discv5.Copy.X86_64.writeBytes n p bytes).read a := by
  induction bytes generalizing m n p with
  | nil => exact same
  | cons b rest ih => exact ih (p + 1) (write_same_cell a p b same)

theorem copied_bytes {g : Grants} {s : Cpu} (entry : Entry g s) (fits : Fits s) {a : Address}
    (outside : ¬(stack s).Contains a) :
    (copiedState s).mem.read a = (publishedMemory s (sourceBytes s)).read a := by
  have count : BitVec.ofNat 64 (sourceBytes s).length = lengthWord s := by
    rw [source_length]
    change BitVec.ofNat 64 (lengthWord s).toNat = _
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [copied_memory entry fits]
  unfold publishedMemory
  rw [count]
  apply bytes_same_cell
  change ((spills s 6).writeSize .q (bufferRoot s + 8#64) 24 |>.writeSize .q
      (bufferRoot s + 16#64) (lengthWord s) |>.writeSize .q (spillAddress s 8) (copyResume s)).read a = _
  unfold Mem.writeSize
  rw [writeN_outside]
  · apply writeN_same_cell
    apply writeN_same_cell
    exact spill_outside entry 6 (by decide) outside
  · intro i hi eq
    exact outside (eq ▸ spill_span entry (by decide : 0 < 8) (by decide : 8 ≤ 8) i hi)

theorem result_for {s t : Cpu} (plain : ResultFor s t (copyRecord (bufferSize s) (sourceBytes s))) :
    Result s t :=
  ⟨plain, fun _ relation => source_eq_ethlib relation ▸ plain⟩

theorem emitted_result {g : Grants} {s t : Cpu} (entry : Entry g s) (fits : Fits s) (code : t.regs.rax = 0)
    (memory : t.mem = (copiedState s).mem) : Result s t := by
  apply result_for
  unfold copyRecord
  rw [source_length, if_pos fits]
  exact ⟨code, fun _ off => memory.symm ▸ copied_bytes entry fits off⟩

theorem short_result {g : Grants} {s t : Cpu} (entry : Entry g s) (fits : ¬Fits s) (code : t.regs.rax = 1)
    (memory : t.mem = spills s 6) : Result s t := by
  apply result_for
  unfold copyRecord
  rw [source_length, if_neg fits]
  exact ⟨code, fun _ off => memory.symm ▸ spill_outside entry 6 (by decide) off⟩

end Discv5.LocalRecord.X86_64
