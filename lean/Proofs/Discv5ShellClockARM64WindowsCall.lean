import Proofs.Discv5ShellClockARM64WindowsPrologue
import Proofs.Discv5NodeCountARM64Step
import Proofs.Discv5ShellNowARM64System

namespace Discv5.ShellClock.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded)
open Discv5.Model.NodeCount.ARM64 (writeAt eval_constant eval_move move constant)
open Discv5.Bucket.ARM64 (savedBytes)

set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

def savedOutput (s : State) : State := writeAt (pushed s 4) 19 (destination s) (sitePC s.pc 6)
def defaultError (s : State) : State := writeAt (savedOutput s) 20 8 (sitePC s.pc 7)
def childEntry (s : State) : State := writeAt (defaultError s) 30 (sitePC s.pc 8) (childBase s.pc)

theorem site_advance (base : Address) (site : Nat) : sitePC base site + 4#64 = sitePC base (site+1) := by
  unfold sitePC
  rw [BitVec.add_assoc, show 4#64 = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add, Nat.mul_succ]

theorem call_target (base : Address) : sitePC base 7 + (-108#64) = childBase base := by
  unfold sitePC childBase
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem prepare {clockAPI rngAPI : Address} {s : State} (entry : Entry clockAPI rngAPI s) (reply : RandomCompletion) :
    Replay s.pc (continuation s) rngAPI (destination s) reply s
      (setupTrace s ++ [⟨sitePC s.pc 5, none, none, none⟩, ⟨sitePC s.pc 6, none, none, none⟩,
        ⟨sitePC s.pc 7, none, none, none⟩]) (childEntry s) := by
  have image : Loaded words s.pc (pushed s 4).mem := by
    change Loaded words s.pc (s.mem.writeBytes (frame s).base (savedBytes s 4))
    exact caller_image_after_pushes entry (by rw [Discv5.Bucket.ARM64.saved_length]; decide)
  have move : (program s.pc).evalInst instructions[5]! (pushed s 4) = savedOutput s := by
    change execInstWithSvc noSyscalls (move 19 0) (pushed s 4) = _
    rw [eval_move _ 19 0 (by decide)]
    change writeAt (pushed s 4) 19 (destination s) (sitePC s.pc 5 + 4#64) = _
    rw [site_advance]
    rfl
  have h5 := retire reply entry ⟨5, by decide⟩ image entry.running rfl move
  have constant : (program s.pc).evalInst instructions[6]! (savedOutput s) = defaultError s := by
    change execInstWithSvc noSyscalls (constant 20 8) (savedOutput s) = _
    rw [eval_constant _ 20 8 (by decide)]
    change writeAt (savedOutput s) 20 8 (sitePC s.pc 6 + 4#64) = _
    rw [site_advance]
    rfl
  have image6 : Loaded words s.pc (savedOutput s).mem := image
  have h6 := retire reply entry ⟨6, by decide⟩ image6 entry.running rfl constant
  have branch : (program s.pc).evalInst instructions[7]! (defaultError s) = childEntry s := by
    change writeAt (defaultError s) 30 (sitePC s.pc 7 + 4#64) (sitePC s.pc 7 + (-108#64)) = _
    rw [site_advance, call_target]
    rfl
  have image7 : Loaded words s.pc (defaultError s).mem := image
  have h7 := retire reply entry ⟨7, by decide⟩ image7 entry.running rfl branch
  exact (setup entry reply).append (h5.append (h6.append h7))

theorem child_pc (s : State) : (childEntry s).pc = childBase s.pc := by rfl
theorem child_link (s : State) : (childEntry s).readReg64 .lr = sitePC s.pc 8 := by rfl
theorem child_stack (s : State) : (childEntry s).sp = (frame s).base := by rfl
theorem child_memory (s : State) : (childEntry s).mem = s.mem.writeBytes (frame s).base (savedBytes s 4) := by rfl
theorem child_running {clockAPI rngAPI : Address} {s : State} (entry : Entry clockAPI rngAPI s) : (childEntry s).status = .Running := entry.running


theorem child_image_after_pushes {clockAPI rngAPI : Address} {s : State} (entry : Entry clockAPI rngAPI s) :
    Loaded (Discv5.ShellNow.ARM64.System.words .windows) (childBase s.pc) (childEntry s).mem := by
  rw [child_memory]
  intro i
  obtain ⟨align, exec, encoded⟩ := entry.child i
  refine ⟨align, ?_, ?_⟩
  · unfold Memory.canExec
    rwa [Discv5.Copy.ARM64.writeBytes_allPerm]
  · apply Eq.trans (Discv5.Bucket.ARM64.read32_agrees (before := s.mem) ?_) encoded
    intro j hj
    apply stack_prefix_outside entry (by rw [Discv5.Bucket.ARM64.saved_length]; decide)
    intro stackHit
    refine (entry.stable (frame s) (by simp)).2.1 _ ?_ stackHit
    have fit : 4 * i.val + j < (childCode s).size := by
      change 4 * i.val + j < 68
      have := i.isLt
      have length : (Discv5.ShellNow.ARM64.System.words .windows).length = 17 := by decide +kernel
      have bounded : i.val < 17 := by simpa only [length] using this
      omega
    have within := Discv5.Bucket.ARM64.offset_in entry.childValid fit
    change (childCode s).Contains (childBase s.pc + BitVec.ofNat 64 (4 * i.val + j)) at within
    simpa only [Discv5.ShellNow.ARM64.System.sitePC, BitVec.ofNat_add, BitVec.add_assoc] using within

theorem clock_thunk_after_pushes {clockAPI rngAPI : Address} {s : State} (entry : Entry clockAPI rngAPI s) :
    Loaded (Discv5.ShellNow.ARM64.System.importWords .windows)
      (Discv5.ShellNow.ARM64.System.importPC .windows (childBase s.pc)) (childEntry s).mem := by
  rw [child_memory]
  intro i
  obtain ⟨align, exec, encoded⟩ := entry.clockThunk i
  refine ⟨align, ?_, ?_⟩
  · unfold Memory.canExec
    rwa [Discv5.Copy.ARM64.writeBytes_allPerm]
  · apply Eq.trans (Discv5.Bucket.ARM64.read32_agrees (before := s.mem) ?_) encoded
    intro j hj
    apply stack_prefix_outside entry (by rw [Discv5.Bucket.ARM64.saved_length]; decide)
    intro stackHit
    refine (entry.stable (frame s) (by simp)).2.2.2.2.1 _ ?_ stackHit
    have fit : 4 * i.val + j < (clockImportCode s).size := by
      change 4 * i.val + j < 12
      have length : (Discv5.ShellNow.ARM64.System.importWords .windows).length = 3 := by decide +kernel
      have bounded : i.val < 3 := by simpa only [length] using i.isLt
      omega
    have within := Discv5.Bucket.ARM64.offset_in entry.clockImportValid fit
    change (clockImportCode s).Contains (Discv5.ShellNow.ARM64.System.importPC .windows (childBase s.pc) + BitVec.ofNat 64 (4 * i.val + j)) at within
    simpa only [Discv5.ShellNow.ARM64.System.sitePC, BitVec.ofNat_add, BitVec.add_assoc] using within

theorem clock_slot_after_pushes {clockAPI rngAPI : Address} {s : State} (entry : Entry clockAPI rngAPI s) :
    (childEntry s).mem.read64 (Discv5.ShellNow.ARM64.System.slot .windows (childBase s.pc)) = clockAPI := by
  rw [child_memory]
  apply Eq.trans ?_ entry.clockAddress
  apply Discv5.ENREndpoint.ARM64.read64_same
  intro j hj
  apply stack_prefix_outside entry (by rw [Discv5.Bucket.ARM64.saved_length]; decide)
  intro stackHit
  apply (entry.stable (frame s) (by simp)).2.2.2.2.2 _ ?_ stackHit
  have inside := Discv5.Bucket.ARM64.offset_in entry.clockSlotValid (show j < (clockImportSlot s).size by simpa [clockImportSlot] using hj)
  exact inside

theorem child_return_outside {clockAPI rngAPI : Address} {s : State} (entry : Entry clockAPI rngAPI s) :
    ¬ (childCode s).Contains (sitePC s.pc 8) := by
  intro hit
  have childNat : (childBase s.pc).toNat = s.pc.toNat - 80 := by
    unfold childBase
    rw [BitVec.toNat_sub_of_le (by change 80 ≤ s.pc.toNat; exact entry.codeRoom)]
    rfl
  have resumeNat : (sitePC s.pc 8).toNat = s.pc.toNat + 32 := by
    unfold sitePC
    change (s.pc + 32#64).toNat = _
    apply BitVec.toNat_add_of_lt
    have valid := entry.codeValid
    change s.pc.toNat + 92 ≤ 2^64 at valid
    change s.pc.toNat + 32 < 2^64
    omega
  change (childBase s.pc).toNat ≤ (sitePC s.pc 8).toNat ∧
    (sitePC s.pc 8).toNat < (childBase s.pc).toNat + 68 at hit
  rw [resumeNat, childNat] at hit
  have room := entry.codeRoom
  omega

theorem child_stack_base (s : State) :
    Discv5.ShellNow.ARM64.System.output (childEntry s) = (childFrame s).base := by
  change s.sp - 64#64 - 64#64 - 16#64 = s.sp - 144#64
  bv_decide

theorem outside_child_frame (s : State) (a : Address)
    (away : ¬ Discv5.ShellSockaddr.ARM64.Within (childFrame s).base 80 a) :
    ¬ Discv5.ShellNow.ARM64.System.FrameByte .windows (childEntry s) a := by
  intro hit
  apply away
  have output := child_stack_base s
  rcases hit with ⟨i, hi, eq⟩ | ⟨i, hi, eq⟩
  · refine ⟨16 + i, by omega, ?_⟩
    rw [eq, BitVec.ofNat_add, ← BitVec.add_assoc, ← output]
    change Discv5.ShellNow.ARM64.System.stack (childEntry s) + BitVec.ofNat 64 i =
      (Discv5.ShellNow.ARM64.System.stack (childEntry s) - 16#64) + 16#64 + BitVec.ofNat 64 i
    exact congrArg (fun base : Address => base + BitVec.ofNat 64 i)
      (BitVec.sub_add_cancel (Discv5.ShellNow.ARM64.System.stack (childEntry s)) 16#64).symm
  · exact ⟨i, by omega, eq.trans (by rw [output])⟩

theorem checked_child_entry {clockAPI rngAPI : Address} {s : State} (entry : Entry clockAPI rngAPI s) :
    Discv5.ShellNow.ARM64.System.Entry .windows clockAPI (childEntry s) := by
  constructor
  · rw [child_pc]; exact child_image_after_pushes entry
  · rw [child_pc]; exact clock_thunk_after_pushes entry
  · exact child_running entry
  · change (childCode s).Valid; exact entry.childValid
  · change (clockImportCode s).Valid; exact entry.clockImportValid
  · change (clockImportSlot s).Valid; exact entry.clockSlotValid
  · rw [child_pc, child_memory]
    exact Discv5.Bucket.ARM64.write_bytes_preserves_read _ _ _ _ _ entry.clockSlotRead
  · rw [child_pc]; exact clock_slot_after_pushes entry
  · rw [child_memory]; unfold Memory.canExec
    rw [Discv5.Copy.ARM64.writeBytes_allPerm]
    exact entry.clockExecutable
  · exact entry.clockAligned
  · change ¬ (childCode s).Contains clockAPI ∧ ¬ (clockImportCode s).Contains clockAPI
    exact entry.clockOutside
  · rw [child_stack]
    change 80 ≤ (s.sp - 64#64).toNat
    rw [BitVec.toNat_sub_of_le (by change 64 ≤ s.sp.toNat; have := entry.stackRoom; omega)]
    change 80 ≤ s.sp.toNat - 64
    have := entry.stackRoom
    omega
  · rw [child_stack]; exact frame_aligned entry
  · simp only [Discv5.ShellNow.ARM64.System.frameStart, Discv5.ShellNow.ARM64.System.frameExtent]
    rw [child_stack_base, child_memory]
    exact Discv5.Bucket.ARM64.write_bytes_preserves_read _ _ _ _ _ entry.childRead
  · simp only [Discv5.ShellNow.ARM64.System.frameStart, Discv5.ShellNow.ARM64.System.frameExtent]
    rw [child_stack_base, child_memory]
    unfold Memory.canWrite at *
    rw [Discv5.Copy.ARM64.writeBytes_allPerm]
    exact entry.childWrite
  · intro a inside
    simp only [Discv5.ShellNow.ARM64.System.frameStart, Discv5.ShellNow.ARM64.System.frameExtent] at inside
    obtain ⟨i, hi, eq⟩ := inside
    have stackHit : (childFrame s).Contains a := by
      rw [eq, child_stack_base]
      exact Discv5.Bucket.ARM64.offset_in entry.childFrameValid hi
    have stable := entry.stable (childFrame s) (by simp)
    change ¬ (childCode s).Contains a ∧ ¬ (clockImportCode s).Contains a ∧ ¬ (clockImportSlot s).Contains a
    exact ⟨fun hit => stable.2.1 a hit stackHit,
      fun hit => stable.2.2.2.2.1 a hit stackHit,
      fun hit => stable.2.2.2.2.2 a hit stackHit⟩
  · unfold Discv5.ShellNow.ARM64.System.continuation
    rw [child_link, child_memory]
    have loaded := caller_image_after_pushes entry (bytes := savedBytes s 4)
      (by rw [Discv5.Bucket.ARM64.saved_length]; decide)
    exact (loaded ⟨8, by decide⟩).2.1
  · unfold Discv5.ShellNow.ARM64.System.continuation
    rw [child_link]
    exact (entry.main ⟨8, by decide⟩).1
  · unfold Discv5.ShellNow.ARM64.System.continuation
    rw [child_link]
    change ¬ (childCode s).Contains (sitePC s.pc 8) ∧ ¬ (clockImportCode s).Contains (sitePC s.pc 8) ∧ sitePC s.pc 8 ≠ clockAPI
    exact ⟨child_return_outside entry, entry.childReturnOutside⟩

theorem checked_child_run (callee : Equal Discv5.ShellNow.ARM64.Windows.requirements)
    {clockAPI rngAPI : Address} {s : State} (entry : Entry clockAPI rngAPI s)
    (clock : Discv5.ShellNow.ARM64.System.Completion) :
    ∃ t events, Discv5.ShellNow.ARM64.System.Returned .windows (childBase s.pc) clockAPI (sitePC s.pc 8) clock
        (childEntry s) events t ∧ events.length ≤ 21 ∧
      t.readReg64 .x0 = Discv5.ShellNow.ARM64.System.result .windows clock.value ∧
      Discv5.ShellNow.ARM64.System.ABI (childEntry s) t ∧
      (∀ a, ¬ Discv5.ShellSockaddr.ARM64.Within (childFrame s).base 80 a →
        t.mem.cells a = (childEntry s).mem.cells a) ∧
      (∀ v trace, Discv5.ShellNow.ARM64.System.Returned .windows (childBase s.pc) clockAPI (sitePC s.pc 8) clock
        (childEntry s) trace v → v = t ∧ trace = events) := by
  have valid := checked_child_entry entry
  obtain ⟨t, events, done, bounded, unique⟩ := callee.termination clockAPI clock (childEntry s) valid
  have result := callee.reference clockAPI clock (childEntry s) t events valid done
  have abi := callee.abi clockAPI clock (childEntry s) t events valid done
  have safety := callee.memorySafety clockAPI clock (childEntry s) t events valid done
  refine ⟨t, events, ?_, bounded, result, abi, ?_, ?_⟩
  · simpa only [child_pc, Discv5.ShellNow.ARM64.System.continuation, child_link] using done
  · exact fun a away => safety.2 a (outside_child_frame s a away)
  · intro v trace other
    apply unique v trace
    simpa only [child_pc, Discv5.ShellNow.ARM64.System.continuation, child_link] using other

end Discv5.ShellClock.ARM64.Windows
