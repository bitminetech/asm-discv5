import Proofs.Discv5ShellClockX86_64WindowsPublic

namespace Discv5.ShellClock.X86_64.Windows
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Windows (Grants Completion)
open Discv5.Bucket.X86_64 (spillAddress)
open Discv5.ENREndpoint.X86_64 (region_offset)
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem slot_grant {g : Grants} {ca ra : Val} {s : Cpu} (entry : Entry g ca ra s) (i : Slot)
    (rd wr : Option (Val × Nat))
    (reads : ∀ a n, rd = some (a,n) → ∀ j < n,
      (frame s.regs.rsp).Contains (a + BitVec.ofNat 64 j) ∨ (returnSlot s.regs.rsp).Contains (a + BitVec.ofNat 64 j) ∨ (rngSlot s.rip).Contains (a + BitVec.ofNat 64 j))
    (writes : ∀ a n, wr = some (a,n) → ∀ j < n,
      (frame s.regs.rsp).Contains (a + BitVec.ofNat 64 j) ∨ (tick s).Contains (a + BitVec.ofNat 64 j)) :
    Granted g ra s ⟨pcAt s.rip i, width i, rd, wr, none⟩ := by
  refine ⟨by simp, ?_, ?_, ?_, by simp⟩
  · intro _ j fit
    have inside := slotByte entry i j fit
    exact ⟨Or.inl inside, entry.codeGrant _ (Or.inl inside)⟩
  · intro a n eq j fit
    have inside := reads a n eq j fit
    have grant := entry.readGrant _ (by rcases inside with h | h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr (Or.inr h))))
    exact ⟨inside, grant⟩
  · intro a n eq j fit
    have inside := writes a n eq j fit
    have grant := entry.writeGrant _ (by rcases inside with h | h; exact Or.inl h; exact Or.inr (Or.inr h))
    exact ⟨inside, grant⟩

theorem quiet_grant {g : Grants} {ca ra : Val} {s : Cpu} (entry : Entry g ca ra s) (i : Slot) :
    Granted g ra s ⟨pcAt s.rip i, width i, none, none, none⟩ := by
  apply slot_grant entry <;> simp

theorem stack_read_grant {g : Grants} {ca ra : Val} {s : Cpu} (entry : Entry g ca ra s) (i : Slot) (n : Nat)
    (positive : 0 < n) (fit : n ≤ 12) :
    Granted g ra s ⟨pcAt s.rip i, width i, some (spillAddress s n, 8), none, none⟩ := by
  apply slot_grant entry
  · intro a width eq j bound
    simp only [Option.some.injEq, Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    exact Or.inl (slot_inside entry positive fit bound)
  · simp

theorem stack_write_grant {g : Grants} {ca ra : Val} {s : Cpu} (entry : Entry g ca ra s) (i : Slot) (n : Nat)
    (positive : 0 < n) (fit : n ≤ 12) :
    Granted g ra s ⟨pcAt s.rip i, width i, none, some (spillAddress s n, 8), none⟩ := by
  apply slot_grant entry
  · simp
  · intro a width eq j bound
    simp only [Option.some.injEq, Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    exact Or.inl (slot_inside entry positive fit bound)

theorem return_grant {g : Grants} {ca ra : Val} {s : Cpu} (entry : Entry g ca ra s) :
    Granted g ra s ⟨pcAt s.rip 32, width 32, some (s.regs.rsp, 8), none, none⟩ := by
  apply slot_grant entry
  · intro a width eq j bound
    simp only [Option.some.injEq, Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    exact Or.inr (Or.inl (region_offset _ (entry.valid _ (by simp)) j bound))
  · simp

theorem tick_grant {g : Grants} {ca ra : Val} {s : Cpu} (entry : Entry g ca ra s) :
    Granted g ra s ⟨pcAt s.rip 15, width 15, none, some (output s, 8), none⟩ := by
  apply slot_grant entry
  · simp
  · intro a width eq j bound
    simp only [Option.some.injEq, Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    exact Or.inr (region_offset _ (entry.valid (tick s) (by simp)) j (by change j < 40; omega))

theorem entropy_byte {g : Grants} {ca ra : Val} {s : Cpu} (entry : Entry g ca ra s) (j : Nat) (fit : j < 32) :
    (entropy s).Contains (output s + 8#64 + BitVec.ofNat 64 j) ∧
    (tick s).Contains (output s + 8#64 + BitVec.ofNat 64 j) := by
  have entValid : (entropy s).Valid := by
    have valid := entry.valid (tick s) (by simp)
    change (output s).toNat + 40 ≤ 2^64 at valid
    change (output s + 8#64).toNat + 32 ≤ 2^64
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : (output s).toNat + 8 < 2^64)]
    omega
  exact ⟨region_offset _ entValid j fit, tick_entropy_inside entry j fit⟩

theorem home_byte {g : Grants} {ca ra : Val} {s : Cpu} (entry : Entry g ca ra s) (j : Nat) (fit : j < 32) :
    (home s).Contains (s.regs.rsp - 88#64 + BitVec.ofNat 64 j) ∧
    (frame s.regs.rsp).Contains (s.regs.rsp - 88#64 + BitVec.ofNat 64 j) := by
  have valid : (home s).Valid := by
    have room := entry.stackRoom
    have bound := s.regs.rsp.isLt
    change (s.regs.rsp - 88#64).toNat + 32 ≤ 2^64
    rw [BitVec.toNat_sub_of_le (by change 88 ≤ s.regs.rsp.toNat; omega)]
    simp only [BitVec.toNat_ofNat]
    omega
  refine ⟨region_offset _ valid j fit, ?_⟩
  have inside := home_inside entry j fit
  simpa [BitVec.sub_eq_add_neg, BitVec.add_assoc] using inside

theorem import_grant {g : Grants} {ca ra : Val} {s : Cpu} (entry : Entry g ca ra s) :
    Granted g ra s ⟨(rngThunk s.rip).base, 6, some ((rngSlot s.rip).base, 8), none, none⟩ := by
  refine ⟨by simp, ?_, ?_, by simp, by simp⟩
  · intro _ j fit
    have inside := region_offset _ (entry.valid (rngThunk s.rip) (by simp)) j (by change j < 6; omega)
    exact ⟨Or.inr inside, entry.codeGrant _ (Or.inr (Or.inr (Or.inl inside)))⟩
  · intro a n eq j fit
    simp only [Option.some.injEq, Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    have inside := region_offset _ (entry.valid (rngSlot s.rip) (by simp)) j (by change j < 8; omega)
    exact ⟨Or.inr (Or.inr inside), entry.readGrant _ (Or.inr (Or.inr (Or.inr (Or.inr inside))))⟩

theorem random_grant {g : Grants} {ca ra : Val} {s : Cpu} (entry : Entry g ca ra s) (r : RandomCompletion) :
    Granted g ra s ⟨ra, 0, none, none, some (expectedRandom s r)⟩ := by
  refine ⟨by simp, by simp, by simp, by simp, ?_⟩
  intro call eq
  have eqCall : call = expectedRandom s r := Option.some.inj eq.symm
  subst call
  constructor
  · intro a member
    simp only [expectedRandom, List.mem_map] at member
    obtain ⟨⟨byte, i⟩, listed, rfl⟩ := member
    have get := List.mk_mem_zipIdx_iff_getElem?.mp listed
    have fit := (List.getElem?_eq_some_iff.mp get).1
    have bounded := r.bounded
    obtain ⟨ent, tick⟩ := entropy_byte entry i (by omega)
    exact ⟨ent, entry.writeGrant _ (Or.inr (Or.inr tick))⟩
  · intro a member
    simp only [expectedRandom, List.mem_map] at member
    obtain ⟨⟨i, byte⟩, _, rfl⟩ := member
    obtain ⟨home, frame⟩ := home_byte entry i.val i.isLt
    exact ⟨home, entry.writeGrant _ (Or.inl frame)⟩


theorem caller_granted {g : Grants} {ca ra : Val} {s t : Cpu} (entry : Entry g ca ra s) (clock : Completion)
    (r : RandomCompletion) (checked : Equal Discv5.ShellNow.X86_64.Windows.requirements)
    {trace : Transcript} (run : Completed s ca ra clock r t trace) :
    ∀ e ∈ trace.before ++ trace.after, Granted g ra s e := by
  have facts := completed_traces entry clock r checked run
  have prep := prepared_facts entry
  have o6 (z : Cpu) : observe (afterPush z 6) (instruction 6) = ⟨(afterPush z 6).rip,4,none,none,none⟩ := rfl
  have o7 (z : Cpu) : observe (allocated z) (instruction 7) = ⟨(allocated z).rip,3,none,none,none⟩ := rfl
  have o8 (z : Cpu) : observe (savedOutput z) (instruction 8) = ⟨(savedOutput z).rip,5,none,none,none⟩ := rfl
  have q6 := quiet_grant entry (6 : Slot)
  have q7 := quiet_grant entry (7 : Slot)
  have q8 := quiet_grant entry (8 : Slot)
  have q10 := quiet_grant entry (10 : Slot)
  have q11 := quiet_grant entry (11 : Slot)
  have q12 := quiet_grant entry (12 : Slot)
  have q13 := quiet_grant entry (13 : Slot)
  have q14 := quiet_grant entry (14 : Slot)
  have q16 := quiet_grant entry (16 : Slot)
  have q17 := quiet_grant entry (17 : Slot)
  have q18 := quiet_grant entry (18 : Slot)
  have q19 := quiet_grant entry (19 : Slot)
  have q21 := quiet_grant entry (21 : Slot)
  have q22 := quiet_grant entry (22 : Slot)
  have q23 := quiet_grant entry (23 : Slot)
  have q24 := quiet_grant entry (24 : Slot)
  have q25 := quiet_grant entry (25 : Slot)
  have w0 := stack_write_grant entry (0 : Slot) 1 (by decide) (by decide)
  have w1 := stack_write_grant entry (1 : Slot) 2 (by decide) (by decide)
  have w2 := stack_write_grant entry (2 : Slot) 3 (by decide) (by decide)
  have w3 := stack_write_grant entry (3 : Slot) 4 (by decide) (by decide)
  have w4 := stack_write_grant entry (4 : Slot) 5 (by decide) (by decide)
  have w5 := stack_write_grant entry (5 : Slot) 6 (by decide) (by decide)
  have w9 := stack_write_grant entry (9 : Slot) 12 (by decide) (by decide)
  have w20 := stack_write_grant entry (20 : Slot) 12 (by decide) (by decide)
  have r26 := stack_read_grant entry (26 : Slot) 6 (by decide) (by decide)
  have r27 := stack_read_grant entry (27 : Slot) 5 (by decide) (by decide)
  have r28 := stack_read_grant entry (28 : Slot) 4 (by decide) (by decide)
  have r29 := stack_read_grant entry (29 : Slot) 3 (by decide) (by decide)
  have r30 := stack_read_grant entry (30 : Slot) 2 (by decide) (by decide)
  have r31 := stack_read_grant entry (31 : Slot) 1 (by decide) (by decide)
  have ret := return_grant entry
  have store := tick_grant entry
  have imported := import_grant entry
  have rand := random_grant entry r
  change Granted g ra s ⟨s.rip + 10#64, 4, none, none, none⟩ at q6
  change Granted g ra s ⟨s.rip + 14#64, 3, none, none, none⟩ at q7
  change Granted g ra s ⟨s.rip + 17#64, 5, none, none, none⟩ at q8
  change Granted g ra s ⟨s.rip + 27#64, 1, none, none, none⟩ at q10
  change Granted g ra s ⟨s.rip + 28#64, 1, none, none, none⟩ at q11
  change Granted g ra s ⟨s.rip + 29#64, 1, none, none, none⟩ at q12
  change Granted g ra s ⟨s.rip + 30#64, 1, none, none, none⟩ at q13
  change Granted g ra s ⟨s.rip + 31#64, 1, none, none, none⟩ at q14
  change Granted g ra s ⟨s.rip + 35#64, 2, none, none, none⟩ at q16
  change Granted g ra s ⟨s.rip + 37#64, 4, none, none, none⟩ at q17
  change Granted g ra s ⟨s.rip + 41#64, 6, none, none, none⟩ at q18
  change Granted g ra s ⟨s.rip + 47#64, 6, none, none, none⟩ at q19
  change Granted g ra s ⟨s.rip + 58#64, 2, none, none, none⟩ at q21
  change Granted g ra s ⟨s.rip + 60#64, 2, none, none, none⟩ at q22
  change Granted g ra s ⟨s.rip + 62#64, 2, none, none, none⟩ at q23
  change Granted g ra s ⟨s.rip + 64#64, 3, none, none, none⟩ at q24
  change Granted g ra s ⟨s.rip + 67#64, 4, none, none, none⟩ at q25
  change Granted g ra s ⟨s.rip + 0#64, 1, none, some (spillAddress s 1,8), none⟩ at w0
  change Granted g ra s ⟨s.rip + 1#64, 1, none, some (spillAddress s 2,8), none⟩ at w1
  change Granted g ra s ⟨s.rip + 2#64, 2, none, some (spillAddress s 3,8), none⟩ at w2
  change Granted g ra s ⟨s.rip + 4#64, 2, none, some (spillAddress s 4,8), none⟩ at w3
  change Granted g ra s ⟨s.rip + 6#64, 2, none, some (spillAddress s 5,8), none⟩ at w4
  change Granted g ra s ⟨s.rip + 8#64, 2, none, some (spillAddress s 6,8), none⟩ at w5
  change Granted g ra s ⟨s.rip + 22#64, 5, none, some (spillAddress s 12,8), none⟩ at w9
  change Granted g ra s ⟨s.rip + 53#64, 5, none, some (spillAddress s 12,8), none⟩ at w20
  change Granted g ra s ⟨s.rip + 71#64, 2, some (spillAddress s 6,8), none, none⟩ at r26
  change Granted g ra s ⟨s.rip + 73#64, 2, some (spillAddress s 5,8), none, none⟩ at r27
  change Granted g ra s ⟨s.rip + 75#64, 2, some (spillAddress s 4,8), none, none⟩ at r28
  change Granted g ra s ⟨s.rip + 77#64, 2, some (spillAddress s 3,8), none, none⟩ at r29
  change Granted g ra s ⟨s.rip + 79#64, 1, some (spillAddress s 2,8), none, none⟩ at r30
  change Granted g ra s ⟨s.rip + 80#64, 1, some (spillAddress s 1,8), none, none⟩ at r31
  change Granted g ra s ⟨s.rip + 81#64,1,some (s.regs.rsp,8),none,none⟩ at ret
  change Granted g ra s ⟨s.rip + 32#64,3,none,some (output s,8),none⟩ at store
  simp only [BitVec.add_zero] at w0
  have p6 : (afterPush s 6).rip = s.rip + 10#64 := rfl
  have p7 : (allocated s).rip = s.rip + 14#64 := rfl
  have p8 : (savedOutput s).rip = s.rip + 17#64 := by
    rw [prep.2.2.2.2.1]
    rfl
  rw [facts.1, facts.2]
  simp only [beforeExpected, o6, o7, o8, p6, p7, p8]
  by_cases success : r.status = 0#32 <;>
    simp [afterExpected, success, prologueTrace, prologueEvent, nopTrace, nopEvent,
      returnExpected, popExpected, offsets, BitVec.add_assoc, q6, q7, q8, q10, q11, q12, q13, q14, q16, q17, q18, q19, q21, q22, q23, q24, q25, w0, w1, w2, w3, w4, w5, w9, w20, r26, r27, r28, r29, r30, r31, ret, store, imported, rand]

theorem child_granted {g : Grants} {ca ra : Val} {s t : Cpu} (entry : Entry g ca ra s) (clock : Completion)
    (r : RandomCompletion) (checked : Equal Discv5.ShellNow.X86_64.Windows.requirements)
    {trace : Transcript} (run : Completed s ca ra clock r t trace) :
    ∀ e ∈ trace.clock, Discv5.ShellNow.X86_64.Windows.Granted g ca (childEntry s) e := by
  obtain ⟨child, done⟩ := completed_clock entry clock r run
  exact (checked.memorySafety g ca clock (childEntry s) child trace.clock (child_entry entry) done).1

theorem before_prefix_granted {g : Grants} {ca ra : Val} {s t mid : Cpu} (entry : Entry g ca ra s) (clock : Completion)
    (r : RandomCompletion) (checked : Equal Discv5.ShellNow.X86_64.Windows.requirements)
    {trace : Transcript} (run : Completed s ca ra clock r t trace)
    {front : List Observation} (segment : Replay r ra s.rip (childBase s.rip) (output s) s front mid) :
    ∀ e ∈ front, Granted g ra s e := by
  obtain ⟨_, rest, tail⟩ := before_extend entry r segment
  have complete := segment.append tail
  have grants := caller_granted entry clock r checked run
  cases run with
  | returned before pc called after endPC =>
    obtain ⟨_, events⟩ := complete.unique_stop entry before (child_pc s) pc
    intro e member
    apply grants e
    apply List.mem_append_left
    rw [← events]
    exact List.mem_append_left _ member

theorem after_prefix_granted {g : Grants} {ca ra : Val} {s t child mid : Cpu} (entry : Entry g ca ra s)
    (clock : Completion) (r : RandomCompletion) (checked : Equal Discv5.ShellNow.X86_64.Windows.requirements)
    {trace : Transcript} (run : Completed s ca ra clock r t trace)
    {childEvents : List Discv5.ShellNow.X86_64.Windows.Observation}
    (childDone : Discv5.ShellNow.X86_64.Windows.Finished ca clock (childEntry s) child childEvents)
    {front : List Observation} (segment : Replay r ra s.rip (continuation s) (output s) child front mid) :
    ∀ e ∈ front, Granted g ra s e := by
  obtain ⟨_, final, rest, tail, stop⟩ := after_extend entry clock r checked childDone segment
  have complete := segment.append tail
  have grants := caller_granted entry clock r checked run
  cases run with
  | returned before pc called after endPC =>
    obtain ⟨rfl, _⟩ := before.unique_stop entry (prepare entry r) pc (child_pc s)
    obtain ⟨canonical, canonicalEvents, _, _, unique, _⟩ := child_checked entry clock checked
    obtain ⟨eq1, _⟩ := unique _ _ called
    obtain ⟨eq2, _⟩ := unique _ _ childDone
    have same := eq1.trans eq2.symm
    subst same
    obtain ⟨_, events⟩ := complete.unique_stop entry after stop endPC
    intro e member
    apply grants e
    apply List.mem_append_right
    rw [← events]
    exact List.mem_append_left _ member

theorem child_prefix_granted {g : Grants} {ca ra : Val} {s mid : Cpu} (entry : Entry g ca ra s) (clock : Completion)
    (checked : Equal Discv5.ShellNow.X86_64.Windows.requirements)
    {front : List Discv5.ShellNow.X86_64.Windows.Observation}
    (segment : Discv5.ShellNow.X86_64.Windows.Replay ca
      (Discv5.ShellNow.X86_64.Windows.continuation (childEntry s)) clock (childEntry s) front mid) :
    ∀ e ∈ front, Discv5.ShellNow.X86_64.Windows.Granted g ca (childEntry s) e := by
  obtain ⟨_, last, rest, tail, stop⟩ := child_progress entry clock checked segment
  have done : Discv5.ShellNow.X86_64.Windows.Finished ca clock (childEntry s) last (front ++ rest) :=
    ⟨segment.append tail, stop⟩
  have grants := (checked.memorySafety g ca clock (childEntry s) last (front ++ rest) (child_entry entry) done).1
  intro e member
  exact grants e (List.mem_append_left _ member)

end Discv5.ShellClock.X86_64.Windows
