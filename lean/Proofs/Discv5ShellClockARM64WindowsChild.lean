import Proofs.Discv5ShellClockARM64WindowsCall

namespace Discv5.ShellClock.ARM64.Windows
open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded)
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

theorem child_saved_registers {s t : State} (abi : Discv5.ShellNow.ARM64.System.ABI (childEntry s) t) :
    t.sp = (frame s).base ∧ t.readReg64 (.gpr 19) = destination s ∧
    t.readReg64 (.gpr 20) = 8#64 ∧ t.readReg64 .lr = sitePC s.pc 8 := by
  obtain ⟨_, _, stack, registers, _⟩ := abi
  refine ⟨stack.trans (child_stack s), ?_, ?_, ?_⟩
  · have same := registers 19 (by decide)
    change t.readReg64 (.gpr 19) = (childEntry s).readReg64 (.gpr 19) at same
    exact same.trans (by rfl)
  · have same := registers 20 (by decide)
    change t.readReg64 (.gpr 20) = (childEntry s).readReg64 (.gpr 20) at same
    exact same.trans (by rfl)
  · have same := registers 30 (by decide)
    change t.readReg64 .lr = (childEntry s).readReg64 .lr at same
    exact same.trans (child_link s)

theorem child_frame {clockAPI rngAPI : Address} {s t : State} (entry : Entry clockAPI rngAPI s)
    (clock : Discv5.ShellNow.ARM64.System.Completion) {events : List Discv5.ShellNow.ARM64.System.Observation}
    (done : Discv5.ShellNow.ARM64.System.Returned .windows (childBase s.pc) clockAPI (sitePC s.pc 8) clock
      (childEntry s) events t) :
    (∀ a, ¬ Discv5.ShellSockaddr.ARM64.Within (childFrame s).base 80 a →
      t.mem.cells a = (childEntry s).mem.cells a) ∧ True := by
  have real : Discv5.ShellNow.ARM64.System.Returned .windows (childEntry s).pc clockAPI
      (Discv5.ShellNow.ARM64.System.continuation (childEntry s)) clock (childEntry s) events t := by
    simpa only [child_pc, Discv5.ShellNow.ARM64.System.continuation, child_link] using done
  have canonical := Discv5.ShellNow.ARM64.System.execute clock (checked_child_entry entry)
  have same := (real.unique canonical).1
  rw [same]
  exact ⟨fun a away => Discv5.ShellNow.ARM64.System.terminal_frame .windows clockAPI clock (childEntry s) a
    (outside_child_frame s a away), trivial⟩

theorem caller_image_after_child {clockAPI rngAPI : Address} {s t : State} (entry : Entry clockAPI rngAPI s)
    (clock : Discv5.ShellNow.ARM64.System.Completion) {events : List Discv5.ShellNow.ARM64.System.Observation}
    (done : Discv5.ShellNow.ARM64.System.Returned .windows (childBase s.pc) clockAPI (sitePC s.pc 8) clock
      (childEntry s) events t) : Loaded words s.pc t.mem := by
  have frame := child_frame entry clock done
  have loaded : Loaded words s.pc (childEntry s).mem := by
    rw [child_memory]
    exact caller_image_after_pushes entry (by rw [Discv5.Bucket.ARM64.saved_length]; decide)
  intro site
  obtain ⟨aligned, exec, codeBytes⟩ := loaded site
  have safe (j : Nat) (hj : j < 4) :
      t.mem.cells (sitePC s.pc site.val + BitVec.ofNat 64 j) =
        (childEntry s).mem.cells (sitePC s.pc site.val + BitVec.ofNat 64 j) := by
    apply frame.1
    rintro ⟨i, hi, eq⟩
    have childPart : (childFrame s).Contains (sitePC s.pc site.val + BitVec.ofNat 64 j) := by
      rw [eq]
      exact Discv5.Bucket.ARM64.offset_in entry.childFrameValid hi
    have fit : 4 * site.val + j < (code s).size := by
      change 4 * site.val + j < 92
      have := site.isLt
      simp only [words, List.length_cons, List.length_nil] at this
      omega
    have codePart := Discv5.Bucket.ARM64.offset_in entry.codeValid fit
    have codePart' : (code s).Contains (sitePC s.pc site.val + BitVec.ofNat 64 j) := by
      simpa only [code, sitePC, Discv5.ShellNow.ARM64.System.sitePC, BitVec.ofNat_add, BitVec.add_assoc] using codePart
    exact (entry.stable (childFrame s) (by simp)).1 _ codePart' childPart
  refine ⟨aligned, ?_, (Discv5.ENREndpoint.ARM64.read32_same _ safe).trans codeBytes⟩
  unfold Memory.canExec at *
  have perms : t.mem.allPerm (fun p => p.x) (sitePC s.pc site.val) 4 =
      (childEntry s).mem.allPerm (fun p => p.x) (sitePC s.pc site.val) 4 := by
    apply Discv5.ENREndpoint.ARM64.allPerm_same
    intro j hj
    exact safe j hj
  exact perms.trans exec

theorem stack_cells_after_child {clockAPI rngAPI : Address} {s t : State} (entry : Entry clockAPI rngAPI s)
    (clock : Discv5.ShellNow.ARM64.System.Completion) {events : List Discv5.ShellNow.ARM64.System.Observation}
    (done : Discv5.ShellNow.ARM64.System.Returned .windows (childBase s.pc) clockAPI (sitePC s.pc 8) clock
      (childEntry s) events t) :
    ∀ a, (frame s).Contains a → t.mem.cells a = (childEntry s).mem.cells a := by
  intro a inFrame
  apply (child_frame entry clock done).1
  rintro ⟨i, hi, eq⟩
  have childPart : (childFrame s).Contains a := by
    rw [eq]
    exact Discv5.Bucket.ARM64.offset_in entry.childFrameValid hi
  exact entry.framesApart a inFrame childPart

theorem code_cells_after_child {clockAPI rngAPI : Address} {s t : State} (entry : Entry clockAPI rngAPI s)
    (clock : Discv5.ShellNow.ARM64.System.Completion) {events : List Discv5.ShellNow.ARM64.System.Observation}
    (done : Discv5.ShellNow.ARM64.System.Returned .windows (childBase s.pc) clockAPI (sitePC s.pc 8) clock
      (childEntry s) events t) :
    ∀ a, (code s).Contains a → t.mem.cells a = s.mem.cells a := by
  intro a inCode
  have childAway : ¬ Discv5.ShellSockaddr.ARM64.Within (childFrame s).base 80 a := by
    rintro ⟨i, hi, eq⟩
    have inside : (childFrame s).Contains a := by
      rw [eq]
      exact Discv5.Bucket.ARM64.offset_in entry.childFrameValid hi
    exact (entry.stable (childFrame s) (by simp)).1 a inCode inside
  have frameAway : ¬ (frame s).Contains a := (entry.stable (frame s) (by simp)).1 a inCode
  rw [(child_frame entry clock done).1 a childAway, child_memory]
  exact stack_prefix_outside entry (by rw [Discv5.Bucket.ARM64.saved_length]; decide) frameAway

theorem stack_reads_after_child {clockAPI rngAPI : Address} {s t : State} (entry : Entry clockAPI rngAPI s)
    (clock : Discv5.ShellNow.ARM64.System.Completion) {events : List Discv5.ShellNow.ARM64.System.Observation}
    (done : Discv5.ShellNow.ARM64.System.Returned .windows (childBase s.pc) clockAPI (sitePC s.pc 8) clock
      (childEntry s) events t) (off : Nat) (fits : off + 8 ≤ 64) :
    t.mem.canRead ((frame s).base + BitVec.ofNat 64 off) 8 = true := by
  have old : (childEntry s).mem.canRead ((frame s).base + BitVec.ofNat 64 off) 8 = true := by
    rw [child_memory]
    apply Discv5.Bucket.ARM64.write_bytes_preserves_read
    have all := entry.frameRead
    rw [show 64 = off + (8 + (64 - (off + 8))) by omega,
      Discv5.Copy.ARM64.canRead_split, Discv5.Copy.ARM64.canRead_split] at all
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp all).2).1
  apply (Discv5.ENREndpoint.ARM64.canRead_same _ _ ?_).trans old
  intro i hi
  apply stack_cells_after_child entry clock done
  have inside : off + i < (frame s).size := by
    change off + i < 64
    omega
  have := Discv5.Bucket.ARM64.offset_in entry.frameValid inside
  simpa only [BitVec.ofNat_add, BitVec.add_assoc] using this

theorem tick_cells_after_child {clockAPI rngAPI : Address} {s t : State} (entry : Entry clockAPI rngAPI s)
    (clock : Discv5.ShellNow.ARM64.System.Completion) {events : List Discv5.ShellNow.ARM64.System.Observation}
    (done : Discv5.ShellNow.ARM64.System.Returned .windows (childBase s.pc) clockAPI (sitePC s.pc 8) clock
      (childEntry s) events t) :
    ∀ a, (tick s).Contains a → t.mem.cells a = s.mem.cells a := by
  intro a inTick
  have childAway : ¬ Discv5.ShellSockaddr.ARM64.Within (childFrame s).base 80 a := by
    rintro ⟨i, hi, eq⟩
    have inside : (childFrame s).Contains a := by
      rw [eq]
      exact Discv5.Bucket.ARM64.offset_in entry.childFrameValid hi
    exact entry.tickChildApart a inTick inside
  have frameAway : ¬ (frame s).Contains a := entry.tickFrameApart a inTick
  rw [(child_frame entry clock done).1 a childAway, child_memory]
  exact stack_prefix_outside entry (by rw [Discv5.Bucket.ARM64.saved_length]; decide) frameAway

theorem tick_write_after_child {clockAPI rngAPI : Address} {s t : State} (entry : Entry clockAPI rngAPI s)
    (clock : Discv5.ShellNow.ARM64.System.Completion) {events : List Discv5.ShellNow.ARM64.System.Observation}
    (done : Discv5.ShellNow.ARM64.System.Returned .windows (childBase s.pc) clockAPI (sitePC s.pc 8) clock
      (childEntry s) events t) (off width : Nat) (fits : off + width ≤ 40) :
    t.mem.canWrite (destination s + BitVec.ofNat 64 off) width = true := by
  have granted : s.mem.canWrite (destination s + BitVec.ofNat 64 off) width = true := by
    have all := entry.tickWrite
    unfold Memory.canWrite at all ⊢
    rw [show 40 = off + (width + (40 - (off + width))) by omega,
      Discv5.Zero.ARM64.allPerm_split, Discv5.Zero.ARM64.allPerm_split] at all
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp all).2).1
  unfold Memory.canWrite at granted ⊢
  apply (Discv5.ENREndpoint.ARM64.allPerm_same _ _ _ ?_).trans granted
  intro i hi
  apply tick_cells_after_child entry clock done
  have inside : off + i < (tick s).size := by
    change off + i < 40
    omega
  have := Discv5.Bucket.ARM64.offset_in entry.tickValid inside
  simpa only [tick, BitVec.ofNat_add, BitVec.add_assoc] using this

end Discv5.ShellClock.ARM64.Windows
