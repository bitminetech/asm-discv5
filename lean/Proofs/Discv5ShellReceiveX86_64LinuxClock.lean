import Proofs.Discv5ShellReceiveX86_64LinuxPrologue
import Proofs.Discv5ShellReceiveX86_64LinuxLocal
import Equal.Discv5ShellNowX86_64Linux

namespace Discv5.ShellReceive.X86_64.Linux

set_option maxRecDepth 4096

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress spills read_write_word)

theorem firstClock_link {g table socket deadline s}
    (e : Entry g table socket deadline s) :
    Discv5.ShellNow.X86_64.Linux.continuation (firstClock s) = s.rip + 31 := by
  unfold Discv5.ShellNow.X86_64.Linux.continuation
  rw [(firstClock_shape e).2.2.1, (firstClock_shape e).2.1]
  exact read_write_word _ _ _

private theorem clock_resume_valid {g table socket deadline s link}
    (e : Entry g table socket deadline s) (returnSite : ClockResume s.rip link) :
    (text s.rip).Contains link := by
  rcases returnSite with eq | eq
  · rw [eq]
    exact offset_in e.codeValid (show 31 < image.length from by decide)
  · rw [eq]
    exact offset_in e.codeValid (show 173 < image.length from by decide)

private theorem clock_not_caller {g table socket deadline s a}
    (e : Entry g table socket deadline s) (inCaller : (text s.rip).Contains a) :
    ¬ (clockText s.rip).Contains a := by
  intro wrongly
  change s.rip.toNat ≤ a.toNat ∧ _ at inCaller
  change (s.rip - 0x2a0#64).toNat ≤ a.toNat ∧
    a.toNat < (s.rip - 0x2a0#64).toNat + 61 at wrongly
  have enough : 672 ≤ s.rip.toNat := by have := e.codeRoom; omega
  rw [BitVec.toNat_sub_of_le enough] at wrongly
  simp only [BitVec.toNat_ofNat] at wrongly
  omega

theorem clock_entry {g table socket deadline s child}
    (e : Entry g table socket deadline s)
    (live : child.ms = none) (stable : Frame s child)
    (atClock : child.rip = clockBase s.rip) (atStack : child.regs.rsp = s.regs.rsp - 224)
    (returnSite : ClockResume s.rip (Discv5.ShellNow.X86_64.Linux.continuation child)) :
    Discv5.ShellNow.X86_64.Linux.Entry g child := by
  have caller := clock_resume_valid e returnSite
  have spNat : child.regs.rsp.toNat = s.regs.rsp.toNat - 224 := by
    rw [atStack, BitVec.toNat_sub_of_le]
    · rfl
    · have := e.stackRoom; simpa using (show 224 ≤ s.regs.rsp.toNat by omega)
  have enough : 24 ≤ child.regs.rsp.toNat := by
    rw [spNat]
    have := e.stackRoom; omega
  have low : (Discv5.ShellNow.X86_64.Linux.frame child.regs.rsp).base =
      (frame s.regs.rsp).base := by
    change child.regs.rsp - 24#64 = s.regs.rsp - 248#64
    rw [atStack, BitVec.sub_sub]
    rfl
  have frameIncluded (a : Val) (inFrame : (Discv5.ShellNow.X86_64.Linux.frame child.regs.rsp).Contains a) :
      (frame s.regs.rsp).Contains a := by
    unfold Region.Contains at inFrame ⊢
    rw [low] at inFrame
    change _ ∧ a.toNat < (frame s.regs.rsp).base.toNat + 24 at inFrame
    change _ ∧ a.toNat < (frame s.regs.rsp).base.toNat + 248
    omega
  have timespecIncluded (a : Val) (inside : (Discv5.ShellNow.X86_64.Linux.timespec child.regs.rsp).Contains a) :
      (frame s.regs.rsp).Contains a := by
    apply frameIncluded
    unfold Region.Contains at inside ⊢
    change (Discv5.ShellNow.X86_64.Linux.frame child.regs.rsp).base.toNat ≤ a.toNat ∧
      a.toNat < (Discv5.ShellNow.X86_64.Linux.frame child.regs.rsp).base.toNat + 16 at inside
    change _ ∧ a.toNat < (Discv5.ShellNow.X86_64.Linux.frame child.regs.rsp).base.toNat + 24
    omega
  have slotIncluded (a : Val) (inside : (Discv5.ShellNow.X86_64.Linux.returnSlot child.regs.rsp).Contains a) :
      (frame s.regs.rsp).Contains a := by
    change child.regs.rsp.toNat ≤ a.toNat ∧ a.toNat < child.regs.rsp.toNat + 8 at inside
    change (s.regs.rsp - 248#64).toNat ≤ a.toNat ∧ a.toNat < (s.regs.rsp - 248#64).toNat + 248
    rw [spNat] at inside
    rw [BitVec.toNat_sub_of_le e.stackRoom]
    change s.regs.rsp.toNat - 248 ≤ a.toNat ∧ a.toNat < s.regs.rsp.toNat - 248 + 248
    have := e.stackRoom
    omega
  refine ⟨?_, live, ?_, enough, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i fit
    rw [atClock, stable]
    · exact e.clockLoaded i fit
    · exact e.codeApart _ (.inr (.inl (offset_in e.clockCodeValid fit)))
  · rw [spNat]
    have := e.stackRoom
    have := e.stackAligned
    omega
  · rw [atClock]
    exact e.clockCodeValid
  · unfold Region.Valid
    rw [low]
    have valid := e.regionsValid (frame s.regs.rsp) (by simp)
    change (frame s.regs.rsp).base.toNat + 248 ≤ 2 ^ 64 at valid
    change (frame s.regs.rsp).base.toNat + 24 ≤ 2 ^ 64
    omega
  · change child.regs.rsp.toNat + 8 ≤ 2 ^ 64
    rw [spNat]
    have := s.regs.rsp.isLt
    omega
  · intro a code inside
    apply e.codeApart a (.inr (.inl ?_)) (.inl (frameIncluded a inside))
    rw [atClock] at code
    exact code
  · intro a slot inside
    change child.regs.rsp.toNat ≤ a.toNat ∧ a.toNat < child.regs.rsp.toNat + 8 at slot
    change (child.regs.rsp - 24#64).toNat ≤ a.toNat ∧ a.toNat < (child.regs.rsp - 24#64).toNat + 24 at inside
    rw [BitVec.toNat_sub_of_le enough] at inside
    change child.regs.rsp.toNat - 24 ≤ a.toNat ∧ a.toNat < child.regs.rsp.toNat - 24 + 24 at inside
    omega
  · intro a code
    rw [atClock] at code
    exact e.codeGrant a (.inr (.inl code))
  · intro a read
    exact e.readGrant a (.inl (read.elim (timespecIncluded a) (slotIncluded a)))
  · intro a write
    exact e.writeGrant a (.inl (timespecIncluded a write))
  · apply (e.readGrant _ (.inl ?_)).2
    rw [atStack]
    simpa using stack_span e (width := 224) (off := 8) (i := 0) (by decide) (by decide)
  · exact ⟨(e.codeGrant _ (.inl caller)).2, (e.codeGrant _ (.inl caller)).1⟩
  · rw [atClock]
    exact clock_not_caller e caller

theorem firstClock_entry {g table socket deadline s} (e : Entry g table socket deadline s) :
    Discv5.ShellNow.X86_64.Linux.Entry g (firstClock s) :=
  clock_entry e (firstClock_shape e).2.2.2 (firstClock_frame e)
    (firstClock_shape e).1 (firstClock_shape e).2.1 (.inl (firstClock_link e))

theorem checked_first_clock {g table socket deadline s}
    (e : Entry g table socket deadline s)
    (c : Discv5.ShellNow.X86_64.Linux.ClockCompletion) :
    ∃ t trace, Discv5.ShellNow.X86_64.Linux.Finished c (firstClock s) t trace ∧
      t.rip = s.rip + 31 ∧ t.regs.rax = Discv5.ShellNow.reference c.reply ∧ trace.length ≤ 17 := by
  have child := firstClock_entry e
  obtain ⟨t, trace, finished, bound, _, _⟩ :=
    X86_64.Linux.discv5_shell_now.equal.termination _ c _ child
  refine ⟨t, trace, finished, finished.2.trans (firstClock_link e), ?_, bound⟩
  exact X86_64.Linux.discv5_shell_now.equal.reference _ _ _ _ _ child finished

structure ClockExit (s child after : Cpu) (reply : Discv5.ShellNow.Reply) : Prop where
  live : after.ms = none
  resume : after.rip = Discv5.ShellNow.X86_64.Linux.continuation child
  rsp : after.regs.rsp = s.regs.rsp - 216
  calleeSaves : ∀ r ∈ [GPR.rbx, .rbp, .r12, .r13, .r14, .r15],
    after.regs.get r = child.regs.get r
  result : after.regs.rax = Discv5.ShellNow.reference reply
  frame : Frame s after
  direction : after.flags.df = child.flags.df
  localFrame : LocalFrame s child.mem after.mem

theorem checked_clock_exit {s child after trace g}
    (pre : Frame s child) (stack : child.regs.rsp = s.regs.rsp - 224)
    (checked : Discv5.ShellNow.X86_64.Linux.Entry g child)
    (c : Discv5.ShellNow.X86_64.Linux.ClockCompletion)
    (run : Discv5.ShellNow.X86_64.Linux.Finished c child after trace) :
    ClockExit s child after c.reply := by
  obtain ⟨live, resume, sp, preserved⟩ := X86_64.Linux.discv5_shell_now.equal.abi _ _ _ _ _ checked run
  have ref := X86_64.Linux.discv5_shell_now.equal.reference _ _ _ _ _ checked run
  obtain ⟨_, stable⟩ := X86_64.Linux.discv5_shell_now.equal.memorySafety _ _ _ _ _ checked run
  have effects := X86_64.Linux.discv5_shell_now.equal.effects _ _ _ _ _ checked run
  refine ⟨live, resume, ?_, ?_, ref, ?_, effects.2.1, ?_⟩
  · rw [sp, stack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  · intro r callee
    apply preserved r
    simp only [List.mem_cons, List.not_mem_nil, or_false] at callee ⊢
    rcases callee with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro a outside
    rw [stable, pre _ outside]
    intro used
    apply outside
    left
    have low : (Discv5.ShellNow.X86_64.Linux.timespec child.regs.rsp).base = (frame s.regs.rsp).base := by
      change child.regs.rsp - 24#64 = s.regs.rsp - 248#64
      rw [stack, BitVec.sub_sub]
      rfl
    change (Discv5.ShellNow.X86_64.Linux.timespec child.regs.rsp).base.toNat ≤ a.toNat ∧
      a.toNat < (Discv5.ShellNow.X86_64.Linux.timespec child.regs.rsp).base.toNat + 16 at used
    rw [low] at used
    change (frame s.regs.rsp).base.toNat ≤ a.toNat ∧ a.toNat < (frame s.regs.rsp).base.toNat + 248
    omega

  · intro a outside
    apply stable
    intro used
    apply outside
    left
    have low : (Discv5.ShellNow.X86_64.Linux.timespec child.regs.rsp).base = (scratch s).base := by
      change child.regs.rsp - 24#64 = s.regs.rsp - 248#64
      rw [stack, BitVec.sub_sub]
      rfl
    change (Discv5.ShellNow.X86_64.Linux.timespec child.regs.rsp).base.toNat ≤ a.toNat ∧
      a.toNat < (Discv5.ShellNow.X86_64.Linux.timespec child.regs.rsp).base.toNat + 16 at used
    rw [low] at used
    change (scratch s).base.toNat ≤ a.toNat ∧ a.toNat < (scratch s).base.toNat + 200
    omega

theorem checked_clock_trace {g table socket deadline s child after trace}
    (e : Entry g table socket deadline s)
    (pc : child.rip = clockBase s.rip) (stack : child.regs.rsp = s.regs.rsp - 224)
    (checked : Discv5.ShellNow.X86_64.Linux.Entry g child)
    (c : Discv5.ShellNow.X86_64.Linux.ClockCompletion)
    (run : Discv5.ShellNow.X86_64.Linux.Finished c child after trace) :
    TraceWithin s (trace.map .clock) := by
  have granted := (X86_64.Linux.discv5_shell_now.equal.memorySafety _ _ _ _ _ checked run).1
  have loanBase : (Discv5.ShellNow.X86_64.Linux.timespec child.regs.rsp).base = (frame s.regs.rsp).base := by
    change child.regs.rsp - 24#64 = s.regs.rsp - 248#64
    rw [stack, BitVec.sub_sub]
    rfl
  have loan (a : Val) (h : (Discv5.ShellNow.X86_64.Linux.timespec child.regs.rsp).Contains a) :
      (frame s.regs.rsp).Contains a := by
    change _ ≤ a.toNat ∧ a.toNat < _ + 16 at h
    rw [loanBase] at h
    change _ ≤ a.toNat ∧ a.toNat < _ + 248
    omega
  have slot (a : Val) (h : (Discv5.ShellNow.X86_64.Linux.returnSlot child.regs.rsp).Contains a) :
      (frame s.regs.rsp).Contains a := by
    change child.regs.rsp.toNat ≤ a.toNat ∧ a.toNat < child.regs.rsp.toNat + 8 at h
    change (s.regs.rsp - 248#64).toNat ≤ a.toNat ∧ a.toNat < (s.regs.rsp - 248#64).toNat + 248
    have enough := e.stackRoom
    rw [stack, BitVec.toNat_sub_of_le (show 224 ≤ s.regs.rsp.toNat by omega)] at h
    rw [BitVec.toNat_sub_of_le enough]
    change s.regs.rsp.toNat - 224 ≤ a.toNat ∧ a.toNat < s.regs.rsp.toNat - 224 + 8 at h
    change s.regs.rsp.toNat - 248 ≤ a.toNat ∧ a.toNat < s.regs.rsp.toNat - 248 + 248
    omega
  intro obs member
  obtain ⟨traceObs, listed, rfl⟩ := List.mem_map.mp member
  obtain ⟨fetch, read, write⟩ := granted traceObs listed
  refine ⟨?_, ?_, ?_⟩
  · intro i fit
    right
    left
    have included := (fetch i fit).1
    rw [pc] at included
    exact included
  · intro p n shape i fit
    left
    exact ((read p n shape i fit).1).elim (loan _) (slot _)
  · intro a used
    exact .inl (loan _ (write a used).1)

end Discv5.ShellReceive.X86_64.Linux
