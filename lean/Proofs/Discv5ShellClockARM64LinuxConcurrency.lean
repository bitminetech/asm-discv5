import Proofs.Discv5ShellClockARM64LinuxPrefix

namespace Discv5.ShellClock.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellClock.RISCV64.Linux (RandomReply)

/-- A concurrent caller with the same public schedule has a matching actual
execution and keeps all memory outside its own leased regions unchanged. -/
theorem concurrent_replay (callee : Equal Discv5.ShellNow.ARM64.Linux.requirements)
    {s u t : State} {clock other : Discv5.ShellNow.ARM64.Linux.Completion}
    {random more : RandomReply} {trace : Transcript}
    (leftEntry : Entry s) (rightEntry : Entry u) (same : PublicEq s u clock other random more)
    (left : Completed s clock random t trace) :
    ∃ v, Completed u other more v trace ∧ v.readReg64 .x0 = t.readReg64 .x0 ∧ FramePreserved u v := by
  obtain ⟨v, otherTrace, right, _, _⟩ := termination callee rightEntry other more
  have traceEq := public_trace callee leftEntry rightEntry same left right
  have statusEq := public_status callee leftEntry rightEntry same left right
  have frame := universal_frame callee rightEntry other more right
  subst otherTrace
  exact ⟨v, right, statusEq.symm, frame⟩

theorem after_prefix_bound (callee : Equal Discv5.ShellNow.ARM64.Linux.requirements)
    {s child reached : State} (entry : Entry s) (clock : Discv5.ShellNow.ARM64.Linux.Completion)
    (random : RandomReply) {clockEvents : List Discv5.ShellNow.ARM64.Linux.Observation}
    (done : Discv5.ShellNow.ARM64.Linux.Returned (childBase s.pc) (sitePC s.pc 8) clock
      (childEntry s) clockEvents child) {events : List Observation}
    (segment : Replay s.pc (continuation s) random child events reached) : events.length ≤ 16 := by
  obtain ⟨terminal, trace, complete, bound, _⟩ := termination callee entry clock random
  have afterBound : trace.after.length ≤ 16 := by
    rw [trace_all callee entry clock random complete]
    by_cases zero : Discv5.ShellNow.reference clock.reply = 0#64
    · simp [canonicalTrace, zero, exitTrace]
    · by_cases full : random.full <;> simp [canonicalTrace, zero, full, randomTrace, statusTrace, returnTrace]
  cases complete with
  | returned before pc link called after endPC =>
    obtain ⟨rfl, _⟩ := before.unique_child entry (prepare entry random) pc (child_pc s)
    obtain ⟨rfl, _⟩ := called.unique done
    rcases segment.compare after with ⟨rest, eq, tail⟩ | ⟨rest, eq, tail⟩
    · have len := congrArg List.length eq
      simp only [List.length_append] at len
      simp only at afterBound
      omega
    · obtain ⟨rfl, rfl⟩ := tail.at_stop endPC
      simp only [List.append_nil] at eq
      rw [eq]
      simp only at afterBound
      omega

theorem entropy_lease (s : State) (entry : Entry s) (reply : RandomReply) :
    s.mem.canWrite (destination s + 8#64) 32 = true ∧
      ∀ a ∈ (expectedRandom s reply).touched, (entropy s).Contains a := by
  constructor
  · have all := entry.tickWrite
    unfold Memory.canWrite at all ⊢
    rw [show 40 = 8 + 32 by decide, Discv5.Zero.ARM64.allPerm_split] at all
    exact (Bool.and_eq_true_iff.mp all).2
  · intro a listed
    obtain ⟨⟨byte, i⟩, member, eq⟩ := List.mem_map.mp listed
    have atIndex := List.mk_mem_zipIdx_iff_getElem?.mp member
    have size := (List.getElem?_eq_some_iff.mp atIndex).1
    have bounded := reply.bytesBounded
    rw [← eq]
    change (entropy s).Contains (destination s + 8#64 + BitVec.ofNat 64 i)
    apply Discv5.Bucket.ARM64.offset_in
    · have valid := entry.tickValid
      change (destination s).toNat + 40 ≤ 2^64 at valid
      change (destination s + 8#64).toNat + 32 ≤ 2^64
      rw [BitVec.toNat_add_of_lt (by simp only [BitVec.toNat_ofNat]; omega)]
      simp only [BitVec.toNat_ofNat]
      omega
    · change i < 32
      omega

theorem child_prefix_le {base stop : Address} {clock : Discv5.ShellNow.ARM64.Linux.Completion}
    {s reached terminal : State} {events full : List Discv5.ShellNow.ARM64.Linux.Observation}
    (segment : Discv5.ShellNow.ARM64.Linux.Prefix base stop clock s events reached)
    (complete : Discv5.ShellNow.ARM64.Linux.Returned base stop clock s full terminal) :
    events.length ≤ full.length := by
  induction segment generalizing terminal full with
  | empty => simp
  | next live inside fetch tail ih =>
    cases complete with
    | done atStop => exact False.elim (inside atStop)
    | next live' inside' fetch' tail' =>
      rw [fetch] at fetch'
      obtain rfl := Option.some.inj fetch'
      simp only [List.length_cons, Nat.succ_le_succ_iff]
      exact ih tail'

theorem child_prefix_bound (callee : Equal Discv5.ShellNow.ARM64.Linux.requirements)
    {s reached : State} (entry : Entry s) (clock : Discv5.ShellNow.ARM64.Linux.Completion)
    {events : List Discv5.ShellNow.ARM64.Linux.Observation}
    (segment : Discv5.ShellNow.ARM64.Linux.Prefix (childBase s.pc) (sitePC s.pc 8) clock
      (childEntry s) events reached) : events.length ≤ 17 := by
  obtain ⟨terminal, full, complete, bound, _⟩ := callee.termination clock (childEntry s) (checked_child_entry entry)
  have actual : Discv5.ShellNow.ARM64.Linux.Returned (childBase s.pc) (sitePC s.pc 8) clock
      (childEntry s) full terminal := by
    simpa only [child_pc, Discv5.ShellNow.ARM64.Linux.continuation, child_link] using complete
  have shorter := child_prefix_le segment actual
  omega

end Discv5.ShellClock.ARM64.Linux
