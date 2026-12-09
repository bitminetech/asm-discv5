import Proofs.Discv5ShellClockARM64LinuxPrologue
import Proofs.Discv5NodeCountARM64Step
import Proofs.Discv5ShellNowARM64Linux

namespace Discv5.ShellClock.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellClock.RISCV64.Linux (RandomReply)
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

theorem prepare {s : State} (entry : Entry s) (reply : RandomReply) :
    Replay s.pc (continuation s) reply s
      (setupTrace s ++ [⟨sitePC s.pc 5, none, none, none⟩, ⟨sitePC s.pc 6, none, none, none⟩,
        ⟨sitePC s.pc 7, none, none, none⟩]) (childEntry s) := by
  have image : ImageLoaded s.pc (pushed s 4).mem := by
    change ImageLoaded s.pc (s.mem.writeBytes (frame s).base (savedBytes s 4))
    exact caller_image_after_pushes entry (by rw [Discv5.Bucket.ARM64.saved_length]; decide)
  have move : (program s.pc reply).evalInst instructions[5]! (pushed s 4) = savedOutput s := by
    change execInstWithSvc noSyscalls (move 19 0) (pushed s 4) = _
    rw [eval_move _ 19 0 (by decide)]
    change writeAt (pushed s 4) 19 (destination s) (sitePC s.pc 5 + 4#64) = _
    rw [site_advance]
    rfl
  have h5 := retire reply entry ⟨5, by decide⟩ image entry.running rfl move
  have constant : (program s.pc reply).evalInst instructions[6]! (savedOutput s) = defaultError s := by
    change execInstWithSvc noSyscalls (constant 20 8) (savedOutput s) = _
    rw [eval_constant _ 20 8 (by decide)]
    change writeAt (savedOutput s) 20 8 (sitePC s.pc 6 + 4#64) = _
    rw [site_advance]
    rfl
  have image6 : ImageLoaded s.pc (savedOutput s).mem := image
  have h6 := retire reply entry ⟨6, by decide⟩ image6 entry.running rfl constant
  have branch : (program s.pc reply).evalInst instructions[7]! (defaultError s) = childEntry s := by
    change writeAt (defaultError s) 30 (sitePC s.pc 7 + 4#64) (sitePC s.pc 7 + (-108#64)) = _
    rw [site_advance, call_target]
    rfl
  have image7 : ImageLoaded s.pc (defaultError s).mem := image
  have h7 := retire reply entry ⟨7, by decide⟩ image7 entry.running rfl branch
  exact (setup entry reply).append (h5.append (h6.append h7))

theorem child_pc (s : State) : (childEntry s).pc = childBase s.pc := by rfl
theorem child_link (s : State) : (childEntry s).readReg64 .lr = sitePC s.pc 8 := by rfl
theorem child_stack (s : State) : (childEntry s).sp = (frame s).base := by rfl
theorem child_memory (s : State) : (childEntry s).mem = s.mem.writeBytes (frame s).base (savedBytes s 4) := by rfl
theorem child_running {s : State} (entry : Entry s) : (childEntry s).status = .Running := entry.running

theorem child_image_after_pushes {s : State} (entry : Entry s) :
    Discv5.ShellNow.ARM64.Linux.ImageLoaded (childBase s.pc) (childEntry s).mem := by
  rw [child_memory]
  intro i
  obtain ⟨align, exec, encoded⟩ := entry.childImage i
  refine ⟨align, ?_, ?_⟩
  · unfold Memory.canExec
    rwa [Discv5.Copy.ARM64.writeBytes_allPerm]
  · apply Eq.trans (Discv5.Bucket.ARM64.read32_agrees (before := s.mem) ?_) encoded
    intro j hj
    apply stack_prefix_outside entry (by rw [Discv5.Bucket.ARM64.saved_length]; decide)
    intro stackHit
    refine (entry.codeApart (frame s) (by simp)).2 _ ?_ stackHit
    have fit : 4 * i.val + j < (childCode s).size := by
      change 4 * i.val + j < 68
      have := i.isLt
      omega
    have within := Discv5.Bucket.ARM64.offset_in entry.childValid fit
    change (childCode s).Contains (childBase s.pc + BitVec.ofNat 64 (4 * i.val + j)) at within
    simpa only [Discv5.ShellNow.ARM64.Linux.sitePC, BitVec.ofNat_add, BitVec.add_assoc] using within

theorem child_buffer (s : State) :
    Discv5.ShellNow.ARM64.Linux.buffer (childEntry s) = (childFrame s).base := by
  change s.sp - 64#64 - 16#64 = s.sp - 80#64
  bv_decide

theorem child_return_outside {s : State} (entry : Entry s) :
    ¬ Discv5.ShellSockaddr.ARM64.Within (childBase s.pc) 68 (sitePC s.pc 8) := by
  rintro ⟨i, hi, eq⟩
  have childNat : (childBase s.pc).toNat = s.pc.toNat - 80 := by
    unfold childBase
    rw [BitVec.toNat_sub_of_le (by change 80 ≤ s.pc.toNat; exact entry.codeRoom)]
    rfl
  have resumeNat : (sitePC s.pc 8).toNat = s.pc.toNat + 32 := by
    unfold sitePC
    change (s.pc + 32#64).toNat = _
    apply BitVec.toNat_add_of_lt
    have valid := entry.codeValid
    change s.pc.toNat + 96 ≤ 2^64 at valid
    change s.pc.toNat + 32 < 2^64
    omega
  have first := congrArg BitVec.toNat eq
  rw [resumeNat, BitVec.toNat_add, childNat] at first
  have bound := s.pc.isLt
  have room := entry.codeRoom
  have small : s.pc.toNat - 80 + i < 2^64 := by omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64), Nat.mod_eq_of_lt small] at first
  omega

theorem checked_child_entry {s : State} (entry : Entry s) :
    Discv5.ShellNow.ARM64.Linux.Entry (childEntry s) := by
  constructor
  · rw [child_pc]
    exact child_image_after_pushes entry
  · exact child_running entry
  · rw [child_pc]
    exact entry.childValid
  · rw [child_stack]
    change 16 ≤ (s.sp - 64#64).toNat
    rw [BitVec.toNat_sub_of_le (by change 64 ≤ s.sp.toNat; have := entry.stackRoom; omega)]
    change 16 ≤ s.sp.toNat - 64
    have := entry.stackRoom
    omega
  · rw [child_stack]
    exact frame_aligned entry
  · rw [child_buffer, child_memory]
    exact Discv5.Bucket.ARM64.write_bytes_preserves_read _ _ _ _ _ entry.childRead
  · rw [child_buffer, child_memory]
    unfold Memory.canWrite at *
    rw [Discv5.Copy.ARM64.writeBytes_allPerm]
    exact entry.childWrite
  · intro a codeHit bufferHit
    obtain ⟨i, hi, eq⟩ := codeHit
    obtain ⟨j, hj, eq'⟩ := bufferHit
    have codePart : (childCode s).Contains a := by
      rw [eq]
      exact Discv5.Bucket.ARM64.offset_in entry.childValid hi
    have stackPart : (childFrame s).Contains a := by
      rw [eq', child_buffer]
      exact Discv5.Bucket.ARM64.offset_in entry.childFrameValid hj
    exact (entry.codeApart (childFrame s) (by simp)).2 a codePart stackPart
  · unfold Discv5.ShellNow.ARM64.Linux.continuation
    rw [child_pc, child_link]
    exact child_return_outside entry
  · unfold Discv5.ShellNow.ARM64.Linux.continuation
    rw [child_link]
    exact (entry.image ⟨8, by decide⟩).1
  · unfold Discv5.ShellNow.ARM64.Linux.continuation
    rw [child_link, child_memory]
    have loaded := caller_image_after_pushes entry (bytes := savedBytes s 4)
      (by rw [Discv5.Bucket.ARM64.saved_length]; decide)
    exact (loaded ⟨8, by decide⟩).2.1

theorem checked_child_run (callee : Equal Discv5.ShellNow.ARM64.Linux.requirements)
    {s : State} (entry : Entry s) (clock : Discv5.ShellNow.ARM64.Linux.Completion) :
    ∃ t events, Discv5.ShellNow.ARM64.Linux.Returned (childBase s.pc) (sitePC s.pc 8) clock
        (childEntry s) events t ∧ events.length ≤ 17 ∧
      t.readReg64 .x0 = Discv5.ShellNow.reference clock.reply ∧
      Discv5.ShellNow.ARM64.Linux.ABI (childEntry s) t ∧
      (∀ a, ¬ Discv5.ShellSockaddr.ARM64.Within (childFrame s).base 16 a →
        t.mem.cells a = (childEntry s).mem.cells a) := by
  have valid := checked_child_entry entry
  obtain ⟨t, events, done, bounded, _⟩ := callee.termination clock (childEntry s) valid
  have result := callee.reference clock (childEntry s) t events valid done
  have abi := callee.abi clock (childEntry s) t events valid done
  have safety := callee.memorySafety clock (childEntry s) t events valid done
  refine ⟨t, events, ?_, bounded, result, abi, ?_⟩
  · simpa only [child_pc, Discv5.ShellNow.ARM64.Linux.continuation, child_link] using done
  · simpa only [child_buffer] using safety.2

theorem child_saved_registers {s t : State} (abi : Discv5.ShellNow.ARM64.Linux.ABI (childEntry s) t) :
    t.sp = (frame s).base ∧ t.readReg64 (.gpr 19) = destination s ∧
    t.readReg64 (.gpr 20) = 8#64 ∧ t.readReg64 .lr = sitePC s.pc 8 := by
  obtain ⟨_, _, stack, registers⟩ := abi
  refine ⟨stack.trans (child_stack s), ?_, ?_, ?_⟩
  · have same := registers 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change t.readReg64 (.gpr 19) = (childEntry s).readReg64 (.gpr 19) at same
    exact same.trans (by rfl)
  · have same := registers 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change t.readReg64 (.gpr 20) = (childEntry s).readReg64 (.gpr 20) at same
    exact same.trans (by rfl)
  · have same := registers 30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change t.readReg64 .lr = (childEntry s).readReg64 .lr at same
    exact same.trans (child_link s)

theorem child_frame {s t : State} (entry : Entry s)
    (clock : Discv5.ShellNow.ARM64.Linux.Completion) {events : List Discv5.ShellNow.ARM64.Linux.Observation}
    (done : Discv5.ShellNow.ARM64.Linux.Returned (childBase s.pc) (sitePC s.pc 8) clock
      (childEntry s) events t) :
    Discv5.ShellNow.ARM64.Linux.Frame (childFrame s).base (childEntry s).mem t.mem := by
  have real : Discv5.ShellNow.ARM64.Linux.Returned (childEntry s).pc
      (Discv5.ShellNow.ARM64.Linux.continuation (childEntry s)) clock (childEntry s) events t := by
    simpa only [child_pc, Discv5.ShellNow.ARM64.Linux.continuation, child_link] using done
  have canonical := Discv5.ShellNow.ARM64.Linux.execute clock (checked_child_entry entry)
  have same := (real.unique canonical).1
  rw [same, ← child_buffer]
  exact Discv5.ShellNow.ARM64.Linux.terminal_frame clock (childEntry s)

theorem caller_image_after_child {s t : State} (entry : Entry s)
    (clock : Discv5.ShellNow.ARM64.Linux.Completion) {events : List Discv5.ShellNow.ARM64.Linux.Observation}
    (done : Discv5.ShellNow.ARM64.Linux.Returned (childBase s.pc) (sitePC s.pc 8) clock
      (childEntry s) events t) : ImageLoaded s.pc t.mem := by
  have frame := child_frame entry clock done
  have loaded : ImageLoaded s.pc (childEntry s).mem := by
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
      change 4 * site.val + j < 96
      have := site.isLt
      omega
    have codePart := Discv5.Bucket.ARM64.offset_in entry.codeValid fit
    have codePart' : (code s).Contains (sitePC s.pc site.val + BitVec.ofNat 64 j) := by
      simpa only [sitePC, BitVec.ofNat_add, BitVec.add_assoc] using codePart
    exact (entry.codeApart (childFrame s) (by simp)).1 _ codePart' childPart
  refine ⟨aligned, ?_, (Discv5.ENREndpoint.ARM64.read32_same _ safe).trans codeBytes⟩
  unfold Memory.canExec at *
  have perms : t.mem.allPerm (fun p => p.x) (sitePC s.pc site.val) 4 =
      (childEntry s).mem.allPerm (fun p => p.x) (sitePC s.pc site.val) 4 := by
    apply Discv5.ENREndpoint.ARM64.allPerm_same
    intro j hj
    exact safe j hj
  exact perms.trans exec

theorem stack_cells_after_child {s t : State} (entry : Entry s)
    (clock : Discv5.ShellNow.ARM64.Linux.Completion) {events : List Discv5.ShellNow.ARM64.Linux.Observation}
    (done : Discv5.ShellNow.ARM64.Linux.Returned (childBase s.pc) (sitePC s.pc 8) clock
      (childEntry s) events t) :
    ∀ a, (frame s).Contains a → t.mem.cells a = (childEntry s).mem.cells a := by
  intro a inFrame
  apply (child_frame entry clock done).1
  rintro ⟨i, hi, eq⟩
  have childPart : (childFrame s).Contains a := by
    rw [eq]
    exact Discv5.Bucket.ARM64.offset_in entry.childFrameValid hi
  exact entry.framesApart a inFrame childPart

theorem code_cells_after_child {s t : State} (entry : Entry s)
    (clock : Discv5.ShellNow.ARM64.Linux.Completion) {events : List Discv5.ShellNow.ARM64.Linux.Observation}
    (done : Discv5.ShellNow.ARM64.Linux.Returned (childBase s.pc) (sitePC s.pc 8) clock
      (childEntry s) events t) :
    ∀ a, (code s).Contains a → t.mem.cells a = s.mem.cells a := by
  intro a inCode
  have childAway : ¬ Discv5.ShellSockaddr.ARM64.Within (childFrame s).base 16 a := by
    rintro ⟨i, hi, eq⟩
    have inside : (childFrame s).Contains a := by
      rw [eq]
      exact Discv5.Bucket.ARM64.offset_in entry.childFrameValid hi
    exact (entry.codeApart (childFrame s) (by simp)).1 a inCode inside
  have frameAway : ¬ (frame s).Contains a := (entry.codeApart (frame s) (by simp)).1 a inCode
  rw [(child_frame entry clock done).1 a childAway, child_memory]
  exact stack_prefix_outside entry (by rw [Discv5.Bucket.ARM64.saved_length]; decide) frameAway

theorem stack_reads_after_child {s t : State} (entry : Entry s)
    (clock : Discv5.ShellNow.ARM64.Linux.Completion) {events : List Discv5.ShellNow.ARM64.Linux.Observation}
    (done : Discv5.ShellNow.ARM64.Linux.Returned (childBase s.pc) (sitePC s.pc 8) clock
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

theorem tick_cells_after_child {s t : State} (entry : Entry s)
    (clock : Discv5.ShellNow.ARM64.Linux.Completion) {events : List Discv5.ShellNow.ARM64.Linux.Observation}
    (done : Discv5.ShellNow.ARM64.Linux.Returned (childBase s.pc) (sitePC s.pc 8) clock
      (childEntry s) events t) :
    ∀ a, (tick s).Contains a → t.mem.cells a = s.mem.cells a := by
  intro a inTick
  have childAway : ¬ Discv5.ShellSockaddr.ARM64.Within (childFrame s).base 16 a := by
    rintro ⟨i, hi, eq⟩
    have inside : (childFrame s).Contains a := by
      rw [eq]
      exact Discv5.Bucket.ARM64.offset_in entry.childFrameValid hi
    exact entry.tickChildApart a inTick inside
  have frameAway : ¬ (frame s).Contains a := entry.tickFrameApart a inTick
  rw [(child_frame entry clock done).1 a childAway, child_memory]
  exact stack_prefix_outside entry (by rw [Discv5.Bucket.ARM64.saved_length]; decide) frameAway

theorem tick_write_after_child {s t : State} (entry : Entry s)
    (clock : Discv5.ShellNow.ARM64.Linux.Completion) {events : List Discv5.ShellNow.ARM64.Linux.Observation}
    (done : Discv5.ShellNow.ARM64.Linux.Returned (childBase s.pc) (sitePC s.pc 8) clock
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

end Discv5.ShellClock.ARM64.Linux
