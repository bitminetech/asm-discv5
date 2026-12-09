import Proofs.Discv5ShellClockX86_64LinuxPublic

namespace Discv5.ShellClock.X86_64.Linux
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Linux (Grants ClockCompletion)
open Discv5.Bucket.X86_64 (spillAddress)
open Discv5.ENREndpoint.X86_64 (region_offset)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem slot_grant {g : Grants} {s : Cpu} (entry : Entry g s) (i : Slot)
    (rd wr : Option (Val × Nat)) (call : Option RandomCall)
    (reads : ∀ a n, rd = some (a,n) → ∀ j < n,
      (frame s.regs.rsp).Contains (a + BitVec.ofNat 64 j) ∨ (returnSlot s.regs.rsp).Contains (a + BitVec.ofNat 64 j))
    (writes : ∀ a n, wr = some (a,n) → ∀ j < n,
      (frame s.regs.rsp).Contains (a + BitVec.ofNat 64 j) ∨ (tick s).Contains (a + BitVec.ofNat 64 j))
    (random : ∀ c, call = some c → ∀ a ∈ c.touched, (entropy s).Contains a ∧ (tick s).Contains a) :
    Granted g s ⟨pcAt s.rip i, width i, rd, wr, call⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j fit
    have inside := slotByte entry i j fit
    exact ⟨inside, entry.codeGrant _ (Or.inl inside)⟩
  · intro a n eq j fit
    have inside := reads a n eq j fit
    exact ⟨inside, entry.readGrant _ inside⟩
  · intro a n eq j fit
    have inside := writes a n eq j fit
    exact ⟨inside, entry.writeGrant _ inside⟩
  · intro c eq a member
    obtain ⟨inside, tick⟩ := random c eq a member
    exact ⟨inside, entry.writeGrant _ (Or.inr tick)⟩

theorem tick_byte {g : Grants} {s : Cpu} (entry : Entry g s) (j : Nat) (fit : j < 8) :
    (tick s).Contains (output s + BitVec.ofNat 64 j) := region_offset _ entry.tickValid j (by change j < 40; omega)

theorem entropy_byte {g : Grants} {s : Cpu} (entry : Entry g s) (j : Nat) (fit : j < 32) :
    (entropy s).Contains (output s + 8#64 + BitVec.ofNat 64 j) ∧
    (tick s).Contains (output s + 8#64 + BitVec.ofNat 64 j) := by
  have tick := region_offset _ entry.tickValid (8+j) (by change 8+j < 40; omega)
  have entValid : (entropy s).Valid := by
    have valid := entry.tickValid
    change (output s).toNat + 40 ≤ 2^64 at valid
    change (output s + 8#64).toNat + 32 ≤ 2^64
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : (output s).toNat + 8 < 2^64)]
    omega
  have ent := region_offset _ entValid j fit
  constructor
  · exact ent
  · simpa [tick, BitVec.ofNat_add, BitVec.add_assoc] using tick

theorem quiet_grant {g : Grants} {s : Cpu} (entry : Entry g s) (i : Slot) :
    Granted g s ⟨pcAt s.rip i, width i, none, none, none⟩ := by
  apply slot_grant entry <;> simp

theorem stack_read_grant {g : Grants} {s : Cpu} (entry : Entry g s) (i : Slot) (n : Nat)
    (positive : 0 < n) (fit : n ≤ 11) :
    Granted g s ⟨pcAt s.rip i, width i, some (spillAddress s n, 8), none, none⟩ := by
  apply slot_grant entry
  · intro a width eq j bound
    simp only [Option.some.injEq, Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    exact Or.inl (slot_inside entry positive fit bound)
  · simp
  · simp

theorem stack_write_grant {g : Grants} {s : Cpu} (entry : Entry g s) (i : Slot) (n : Nat)
    (positive : 0 < n) (fit : n ≤ 11) :
    Granted g s ⟨pcAt s.rip i, width i, none, some (spillAddress s n, 8), none⟩ := by
  apply slot_grant entry
  · simp
  · intro a width eq j bound
    simp only [Option.some.injEq, Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    exact Or.inl (slot_inside entry positive fit bound)
  · simp

theorem return_grant {g : Grants} {s : Cpu} (entry : Entry g s) :
    Granted g s ⟨pcAt s.rip 29, width 29, some (s.regs.rsp, 8), none, none⟩ := by
  apply slot_grant entry
  · intro a width eq j bound
    simp only [Option.some.injEq, Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    exact Or.inr (region_offset _ entry.returnValid j bound)
  · simp
  · simp

theorem tick_grant {g : Grants} {s : Cpu} (entry : Entry g s) :
    Granted g s ⟨pcAt s.rip 12, width 12, none, some (output s, 8), none⟩ := by
  apply slot_grant entry
  · simp
  · intro a width eq j bound
    simp only [Option.some.injEq, Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    exact Or.inr (tick_byte entry j bound)
  · simp

theorem random_grant {g : Grants} {s : Cpu} (entry : Entry g s) (r : RandomCompletion) :
    Granted g s ⟨pcAt s.rip 17, width 17, none, none, some (expectedRandom s r)⟩ := by
  apply slot_grant entry
  · simp
  · simp
  · intro c eq a member
    have cEq : c = expectedRandom s r := Option.some.inj eq.symm
    subst c
    simp only [expectedRandom, List.mem_map] at member
    obtain ⟨⟨byte, i⟩, listed, rfl⟩ := member
    have get := List.mk_mem_zipIdx_iff_getElem?.mp listed
    have fit := (List.getElem?_eq_some_iff.mp get).1
    have bounded := r.reply.bytesBounded
    exact entropy_byte entry i (by omega)

theorem caller_granted {g : Grants} {s t : Cpu} (entry : Entry g s) (clock : ClockCompletion)
    (r : RandomCompletion) {trace : Transcript} (run : Completed s clock r t trace) :
    ∀ e ∈ trace.before ++ trace.after, Granted g s e := by
  have facts := completed_traces entry clock r run
  have prep := prepared_facts entry
  have o6 (q : Cpu) : observe (afterPush q 6) 6 = ⟨(afterPush q 6).rip, 4, none, none, none⟩ := rfl
  have o7 (q : Cpu) : observe (allocated q) 7 = ⟨(allocated q).rip, 3, none, none, none⟩ := rfl
  have o8 (q : Cpu) : observe (savedOutput q) 8 = ⟨(savedOutput q).rip, 5, none, none, none⟩ := rfl
  have q6 := quiet_grant entry (6 : Slot)
  have q7 := quiet_grant entry (7 : Slot)
  have q8 := quiet_grant entry (8 : Slot)
  have q10 := quiet_grant entry (10 : Slot)
  have q11 := quiet_grant entry (11 : Slot)
  have q13 := quiet_grant entry (13 : Slot)
  have q14 := quiet_grant entry (14 : Slot)
  have q15 := quiet_grant entry (15 : Slot)
  have q16 := quiet_grant entry (16 : Slot)
  have q18 := quiet_grant entry (18 : Slot)
  have q19 := quiet_grant entry (19 : Slot)
  have q20 := quiet_grant entry (20 : Slot)
  have q21 := quiet_grant entry (21 : Slot)
  have q22 := quiet_grant entry (22 : Slot)
  have w0 := stack_write_grant entry (0 : Slot) 1 (by decide) (by decide)
  have w1 := stack_write_grant entry (1 : Slot) 2 (by decide) (by decide)
  have w2 := stack_write_grant entry (2 : Slot) 3 (by decide) (by decide)
  have w3 := stack_write_grant entry (3 : Slot) 4 (by decide) (by decide)
  have w4 := stack_write_grant entry (4 : Slot) 5 (by decide) (by decide)
  have w5 := stack_write_grant entry (5 : Slot) 6 (by decide) (by decide)
  have w9 := stack_write_grant entry (9 : Slot) 8 (by decide) (by decide)
  have r23 := stack_read_grant entry (23 : Slot) 6 (by decide) (by decide)
  have r24 := stack_read_grant entry (24 : Slot) 5 (by decide) (by decide)
  have r25 := stack_read_grant entry (25 : Slot) 4 (by decide) (by decide)
  have r26 := stack_read_grant entry (26 : Slot) 3 (by decide) (by decide)
  have r27 := stack_read_grant entry (27 : Slot) 2 (by decide) (by decide)
  have r28 := stack_read_grant entry (28 : Slot) 1 (by decide) (by decide)
  have ret := return_grant entry
  have store := tick_grant entry
  have trap := random_grant entry r
  change Granted g s ⟨s.rip + 10#64, 4, none, none, none⟩ at q6
  change Granted g s ⟨s.rip + 14#64, 3, none, none, none⟩ at q7
  change Granted g s ⟨s.rip + 17#64, 5, none, none, none⟩ at q8
  change Granted g s ⟨s.rip + 27#64, 3, none, none, none⟩ at q10
  change Granted g s ⟨s.rip + 30#64, 2, none, none, none⟩ at q11
  change Granted g s ⟨s.rip + 35#64, 4, none, none, none⟩ at q13
  change Granted g s ⟨s.rip + 39#64, 5, none, none, none⟩ at q14
  change Granted g s ⟨s.rip + 44#64, 2, none, none, none⟩ at q15
  change Granted g s ⟨s.rip + 46#64, 5, none, none, none⟩ at q16
  change Granted g s ⟨s.rip + 53#64, 4, none, none, none⟩ at q18
  change Granted g s ⟨s.rip + 57#64, 2, none, none, none⟩ at q19
  change Granted g s ⟨s.rip + 59#64, 2, none, none, none⟩ at q20
  change Granted g s ⟨s.rip + 61#64, 3, none, none, none⟩ at q21
  change Granted g s ⟨s.rip + 64#64, 4, none, none, none⟩ at q22
  change Granted g s ⟨s.rip + 0#64, 1, none, some (spillAddress s 1, 8), none⟩ at w0
  change Granted g s ⟨s.rip + 1#64, 1, none, some (spillAddress s 2, 8), none⟩ at w1
  change Granted g s ⟨s.rip + 2#64, 2, none, some (spillAddress s 3, 8), none⟩ at w2
  change Granted g s ⟨s.rip + 4#64, 2, none, some (spillAddress s 4, 8), none⟩ at w3
  change Granted g s ⟨s.rip + 6#64, 2, none, some (spillAddress s 5, 8), none⟩ at w4
  change Granted g s ⟨s.rip + 8#64, 2, none, some (spillAddress s 6, 8), none⟩ at w5
  change Granted g s ⟨s.rip + 22#64, 5, none, some (spillAddress s 8, 8), none⟩ at w9
  change Granted g s ⟨s.rip + 68#64, 2, some (spillAddress s 6, 8), none, none⟩ at r23
  change Granted g s ⟨s.rip + 70#64, 2, some (spillAddress s 5, 8), none, none⟩ at r24
  change Granted g s ⟨s.rip + 72#64, 2, some (spillAddress s 4, 8), none, none⟩ at r25
  change Granted g s ⟨s.rip + 74#64, 2, some (spillAddress s 3, 8), none, none⟩ at r26
  change Granted g s ⟨s.rip + 76#64, 1, some (spillAddress s 2, 8), none, none⟩ at r27
  change Granted g s ⟨s.rip + 77#64, 1, some (spillAddress s 1, 8), none, none⟩ at r28
  change Granted g s ⟨s.rip + 78#64, 1, some (s.regs.rsp, 8), none, none⟩ at ret
  change Granted g s ⟨s.rip + 32#64, 3, none, some (output s, 8), none⟩ at store
  change Granted g s ⟨s.rip + 51#64, 2, none, none, some (expectedRandom s r)⟩ at trap
  simp only [BitVec.add_zero] at w0
  have p6 : (afterPush s 6).rip = s.rip + 10#64 := rfl
  have p7 : (allocated s).rip = s.rip + 14#64 := rfl
  have p8 : (savedOutput s).rip = s.rip + 17#64 := by
    rw [prep.2.2.2.2.1]
    rfl
  rw [facts.1, facts.2]
  simp only [beforeExpected, o6, o7, o8, p6, p7, p8]
  by_cases zero : Discv5.ShellNow.reference clock.reply = 0#64 <;> by_cases full : r.reply.full <;>
    simp [zero, full, prologueTrace, prologueEvent, zeroExpected, positiveExpected,
      returnExpected, popExpected, offsets, q6, q7, q8, q10, q11, q13, q14, q15, q16, q18, q19, q20, q21, q22, w0, w1, w2, w3, w4, w5, w9, r23, r24, r25, r26, r27, r28, ret, store, trap]

theorem child_granted {g : Grants} {s t : Cpu} (entry : Entry g s) (clock : ClockCompletion)
    (r : RandomCompletion) {trace : Transcript} (run : Completed s clock r t trace) :
    ∀ e ∈ trace.clock, Discv5.ShellNow.X86_64.Linux.Granted g (childEntry s) e := by
  obtain ⟨child, done⟩ := completed_clock entry clock r run
  exact (X86_64.Linux.discv5_shell_now.equal.memorySafety g clock (childEntry s) child trace.clock
    (child_entry entry) done).1

theorem before_prefix_granted {g : Grants} {s t mid : Cpu} (entry : Entry g s) (clock : ClockCompletion)
    (r : RandomCompletion) {trace : Transcript} (run : Completed s clock r t trace)
    {front : List Observation} (segment : Replay r s.rip (continuation s) (output s) s front mid) :
    ∀ e ∈ front, Granted g s e := by
  obtain ⟨rest, tail⟩ := before_extend entry r segment
  have complete := segment.append tail
  have grants := caller_granted entry clock r run
  cases run with
  | returned before pc called after endPC =>
    obtain ⟨_, events⟩ := complete.unique_child entry before (child_pc s) pc
    intro e member
    apply grants e
    apply List.mem_append_left
    rw [← events]
    exact List.mem_append_left _ member

theorem after_prefix_granted {g : Grants} {s t child mid : Cpu} (entry : Entry g s)
    (clock : ClockCompletion) (r : RandomCompletion) {trace : Transcript}
    (run : Completed s clock r t trace)
    {childEvents : List Discv5.ShellNow.X86_64.Linux.Observation}
    (childDone : Discv5.ShellNow.X86_64.Linux.Finished clock (childEntry s) child childEvents)
    {front : List Observation} (segment : Replay r s.rip (continuation s) (output s) child front mid) :
    ∀ e ∈ front, Granted g s e := by
  obtain ⟨final, rest, tail, stop⟩ := after_extend entry clock r childDone segment
  have complete := segment.append tail
  have grants := caller_granted entry clock r run
  cases run with
  | returned before pc called after endPC =>
    obtain ⟨rfl, _⟩ := before.unique_child entry (prepare entry r) pc (child_pc s)
    obtain ⟨same, _⟩ := called.1.unique childDone.1 called.2 childDone.2
    subst child
    obtain ⟨_, events⟩ := complete.unique_stop after stop endPC
    intro e member
    apply grants e
    apply List.mem_append_right
    rw [← events]
    exact List.mem_append_left _ member

theorem child_prefix_granted {g : Grants} {s mid : Cpu} (entry : Entry g s) (clock : ClockCompletion)
    {front : List Discv5.ShellNow.X86_64.Linux.Observation}
    (segment : Discv5.ShellNow.X86_64.Linux.Replay clock (childEntry s).rip (childEntry s).regs.rsp
      (Discv5.ShellNow.X86_64.Linux.continuation (childEntry s)) (childEntry s) front mid) :
    ∀ e ∈ front, Discv5.ShellNow.X86_64.Linux.Granted g (childEntry s) e := by
  obtain ⟨last, rest, tail, stop⟩ := child_extend entry clock segment
  have done : Discv5.ShellNow.X86_64.Linux.Finished clock (childEntry s) last (front ++ rest) :=
    ⟨segment.append tail, stop⟩
  have grants := (X86_64.Linux.discv5_shell_now.equal.memorySafety g clock (childEntry s) last (front ++ rest)
    (child_entry entry) done).1
  intro e member
  exact grants e (List.mem_append_left _ member)

end Discv5.ShellClock.X86_64.Linux
