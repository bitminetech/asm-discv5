import Proofs.Discv5LocalRecordARM64Payload
import Proofs.Discv5CopyARM64Replay

namespace Discv5.LocalRecord.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in read32_agrees)
open Discv5.Action.ARM64 (group_span write_permission)
open Discv5.Copy.ARM64 (Within)

set_option Elab.async false
set_option maxRecDepth 7000
set_option maxHeartbeats 1000000

def copyEntryState (s : State) : State :=
  ((copyArgs s).writeReg64 .lr (sitePC s.pc 23)).setPC (copyPC s.pc)

theorem call_copy {s : State} (entry : Entry s) (cursor : Cursor s 22 (copyArgs s)) :
    Replay s.pc (retPC s) (copyArgs s) [event s.pc 22] (copyEntryState s) := by
  apply cursor.step entry
  · change ((copyArgs s).writeReg64 .lr ((copyArgs s).pc + 4#64)).setPC
      ((copyArgs s).pc + (-2744#64)) = _
    rw [cursor.pc, next_pc _ (by decide : (23 : Site).val = (22 : Site).val + 1), copy_target]
    rfl
  · change (⟨(copyArgs s).pc, none, none⟩ : Discv5.Bucket.ARM64.Access) = _
    rw [cursor.pc]
    rfl

theorem copy_image {s : State} {m : Memory} (entry : Entry s) (frame : Frame s m) :
    Discv5.Copy.ARM64.ImageLoaded (copyPC s.pc) m := by
  intro i
  obtain ⟨aligned, executable, word⟩ := entry.copyLoaded i
  refine ⟨aligned, ?_, ?_⟩
  · unfold Memory.canExec
    rw [write_permission _ _ _ _ frame.perms]
    exact executable
  · apply Eq.trans (read32_agrees (before := s.mem) ?_) word
    intro j hj
    have code := group_span entry.copyValid (offset := 4 * i.val) (width := 4)
      (by change 4 * i.val + 4 ≤ 48; have := i.isLt; omega) j hj
    apply frame.outside
    rintro (ownStack | ownBuffer)
    · exact entry.stackApart (copyCode s) (by simp [inputs]) _ code ownStack
    · exact entry.bufferApart (copyCode s) (by simp) _ code ownBuffer

theorem payload_valid {s : State} (entry : Entry s) (fits : Fits s) : (payload s).Valid := by
  have outer : (bufferRoot s).toNat + bufferSize s ≤ 2 ^ 64 := entry.bufferValid
  have fit : 24 + originSize s ≤ bufferSize s := fits
  by_cases nonempty : 0 < originSize s
  · change (bufferRoot s + 24#64).toNat + originSize s ≤ 2 ^ 64
    rw [BitVec.toNat_add_of_lt (show (bufferRoot s).toNat + 24 < 2^64 by omega)]
    change (bufferRoot s).toNat + 24 + originSize s ≤ 2 ^ 64
    omega
  · change (bufferRoot s + 24#64).toNat + originSize s ≤ 2 ^ 64
    have bound := (bufferRoot s + 24#64).isLt
    omega

theorem payload_inside {s : State} (entry : Entry s) (fits : Fits s) {a : Address}
    (inside : Within (payload s).base (payload s).size a) : (bufferLoan s).Contains a := by
  obtain ⟨i, hi, rfl⟩ := inside
  exact group_span entry.bufferValid (offset := 24) (width := originSize s) fits i hi

theorem copy_resume_separate {s : State} (entry : Entry s) :
    ¬ Within (copyPC s.pc) 48 (sitePC s.pc 23) := by
  rintro ⟨i, hi, atI⟩
  have inside := offset_in entry.copyValid hi
  change (copyCode s).Contains (copyPC s.pc + BitVec.ofNat 64 i) at inside
  rw [← atI] at inside
  have resume := offset_in entry.callerValid (by decide : 92 < 124)
  change s.pc.toNat ≤ (sitePC s.pc 23).toNat ∧ (sitePC s.pc 23).toNat < s.pc.toNat + 124 at resume
  change (copyPC s.pc).toNat ≤ (sitePC s.pc 23).toNat ∧
    (sitePC s.pc 23).toNat < (copyPC s.pc).toNat + 48 at inside
  have copyNat : (copyPC s.pc).toNat = s.pc.toNat - 2656 :=
    BitVec.toNat_sub_of_le (show 2656 ≤ s.pc.toNat from entry.codeBelow)
  rw [copyNat] at inside
  have low := entry.codeBelow
  omega

theorem copy_entry {s : State} (entry : Entry s) (cursor : Cursor s 22 (copyArgs s)) (fits : Fits s) :
    Discv5.Copy.ARM64.Entry (copyEntryState s) := by
  let u := copyEntryState s
  have mem : u.mem = (copyArgs s).mem := rfl
  have sp : u.sp = (stack s).base := rfl
  have dst : Discv5.Copy.ARM64.destination u = (payload s).base := rfl
  have src : Discv5.Copy.ARM64.source u = (origin s).base := rfl
  have count : Discv5.Copy.ARM64.size u = (origin s).size := rfl
  have ret : Discv5.Copy.ARM64.continuation u = sitePC s.pc 23 := rfl
  refine {
    cursor := {
      live := ⟨copy_image entry cursor.frame, cursor.ready, copy_resume_separate entry⟩
      count := rfl
      writable := ?_
      readable := ?_
      codeSeparate := ?_
      buffersSeparate := ?_ }
    codeValid := entry.copyValid
    sourceValid := ?_
    outputValid := ?_
    stackAligned := ?_
    returnAligned := ?_
    returnExecutable := ?_ }
  · change u.mem.canWrite (Discv5.Copy.ARM64.destination u) (Discv5.Copy.ARM64.size u) = true
    rw [mem, dst, count]
    exact local_grant entry cursor.frame 24 (originSize s) fits
  · change u.mem.canRead (Discv5.Copy.ARM64.source u) (Discv5.Copy.ARM64.size u) = true
    rw [mem, src, count]
    exact cursor.frame.readable _ _ entry.originRead
  · intro a inside hit
    change Within (Discv5.Copy.ARM64.destination u) (Discv5.Copy.ARM64.size u) a at hit
    rw [dst, count] at hit
    obtain ⟨i, hi, rfl⟩ := inside
    exact entry.bufferApart (copyCode s) (by simp) _ (offset_in entry.copyValid hi) (payload_inside entry fits hit)
  · intro a inside hit
    change Within (Discv5.Copy.ARM64.source u) (Discv5.Copy.ARM64.size u) a at inside
    change Within (Discv5.Copy.ARM64.destination u) (Discv5.Copy.ARM64.size u) a at hit
    rw [src, count] at inside
    rw [dst, count] at hit
    obtain ⟨i, hi, rfl⟩ := inside
    exact entry.bufferApart (origin s) (by simp) _ (offset_in entry.originValid hi) (payload_inside entry fits hit)
  · rw [src, count]
    exact entry.originValid
  · rw [dst, count]
    exact payload_valid entry fits
  · change u.sp.toNat % 16 = 0
    rw [sp]
    exact stack_aligned entry
  · rw [ret]
    exact (entry.callerLoaded 23).1
  · rw [mem, ret]
    exact (original_image entry cursor.frame 23).2.1

abbrev CheckedCopy := Equal Discv5.Copy.ARM64.requirements

private theorem read_agrees {m n : Memory} (p : Address) (width : Nat)
    (same : ∀ i < width, m.cells (p + BitVec.ofNat 64 i) = n.cells (p + BitVec.ofNat 64 i)) :
    Discv5.Copy.ARM64.readBytes m p width = Discv5.Copy.ARM64.readBytes n p width := by
  induction width generalizing p with
  | zero => rfl
  | succ width ih =>
    have first : m.cells p = n.cells p := by simpa only [BitVec.add_zero] using same 0 (by omega)
    simp only [Discv5.Copy.ARM64.readBytes, Memory.read8, first, List.cons.injEq, true_and]
    exact ih (p + 1#64) (Discv5.ENREndpoint.ARM64.cells_tail same)

theorem source_agrees {s : State} {m : Memory} (entry : Entry s) (frame : Frame s m) :
    Discv5.Copy.ARM64.readBytes m (origin s).base (origin s).size = sourceBytes s := by
  apply read_agrees
  intro i hi
  have src := offset_in entry.originValid hi
  apply frame.outside
  rintro (onStack | onBuffer)
  · exact entry.stackApart (origin s) (by simp [inputs]) _ src onStack
  · exact entry.bufferApart (origin s) (by simp) _ src onBuffer

def copyTrace (s : State) : List Discv5.Copy.ARM64.Observation :=
  Discv5.Copy.ARM64.callTrace (copyPC s.pc) (payload s).base (origin s).base (origin s).size

theorem copy_outcome {s : State} (checked : CheckedCopy) (entry : Entry s)
    (cursor : Cursor s 22 (copyArgs s)) (fits : Fits s) :
    ∃ t trace, Discv5.Copy.ARM64.Completed (copyEntryState s) t trace ∧
      t.pc = sitePC s.pc 23 ∧ t.status = .Running ∧ t.sp = (stack s).base ∧
      t.tpidrEl0 = s.tpidrEl0 ∧ t.symtab = s.symtab ∧
      t.mem = (copyArgs s).mem.writeBytes (payload s).base (sourceBytes s) ∧
      Frame s t.mem ∧ trace = copyTrace s ∧ trace.length ≤ 5 * originSize s + 4 := by
  let u := copyEntryState s
  have valid : Discv5.Copy.ARM64.Entry u := copy_entry entry cursor fits
  obtain ⟨t, trace, ran, _, _, budget, unique, _⟩ := checked.termination u valid
  obtain ⟨v, vr, returned, kept, written, _⟩ := Discv5.Copy.ARM64.wholeCall valid.cursor rfl
  have vRun : Discv5.Copy.ARM64.Completed u v _ :=
    ⟨vr, returned, (Discv5.Copy.ARM64.kept_status kept).trans valid.cursor.live.running⟩
  obtain ⟨same, events⟩ := unique v _ vRun
  subst v
  have source := source_agrees entry cursor.frame
  have exactMem : t.mem = (copyArgs s).mem.writeBytes (payload s).base (sourceBytes s) := by
    have wr : t.mem = (copyArgs s).mem.writeBytes (payload s).base
        (Discv5.Copy.ARM64.readBytes (copyArgs s).mem (origin s).base (origin s).size) := written
    rw [wr, source]
  have sp : t.sp = (stack s).base := congrArg State.sp kept
  have ctrl : t.tpidrEl0 = s.tpidrEl0 :=
    show (Discv5.Copy.ARM64.kept t).tpidrEl0 = (Discv5.Copy.ARM64.kept u).tpidrEl0 from congrArg State.tpidrEl0 kept
  have syms : t.symtab = s.symtab :=
    show (Discv5.Copy.ARM64.kept t).symtab = (Discv5.Copy.ARM64.kept u).symtab from congrArg State.symtab kept
  refine ⟨t, trace, ran, returned, ran.2.2, sp, ctrl, syms, exactMem, ?_, events.symm, budget⟩
  rw [exactMem]
  apply cursor.frame.store
  intro i hi
  have lt : i < (origin s).size := by
    unfold sourceBytes at hi
    rwa [Discv5.Copy.ARM64.readBytes_length] at hi
  exact .inr (payload_inside entry fits ⟨i, lt, rfl⟩)

end Discv5.LocalRecord.ARM64
