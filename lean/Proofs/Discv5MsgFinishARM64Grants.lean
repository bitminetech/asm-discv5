import Proofs.Discv5MsgFinishARM64Restore

namespace Discv5.MsgFinish.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in setupTrace saveTrace slot)

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

private theorem exec_site {s : State} (entry : Entry s) (i : Site) :
    s.mem.canExec (sitePC s.pc i) 4 = true ∧
      ∀ j < 4, inCode s (sitePC s.pc i + BitVec.ofNat 64 j) := by
  refine ⟨(entry.callerImage i).2.1, ?_⟩
  intro j hj
  refine ⟨callerCode s, by simp [code], ?_⟩
  unfold sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in entry.callerValid (by change 4 * i.val + j < 152; have := i.isLt; omega)

theorem plain_granted {s : State} (entry : Entry s) (i : Site) : Granted s (plain s.pc i) :=
  ⟨(exec_site entry i).1, (exec_site entry i).2, by intro _ _ h; contradiction,
    by intro _ _ h; contradiction⟩

private theorem local_write {s : State} (entry : Entry s) (i : Site) (off width : Nat)
    (fits : off + width ≤ (output s).size) :
    Granted s ⟨sitePC s.pc i, none, some (destination s + BitVec.ofNat 64 off, width)⟩ := by
  refine ⟨(exec_site entry i).1, (exec_site entry i).2, by intro _ _ h; contradiction, ?_⟩
  intro a n signature j hj
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj signature)
  refine ⟨.inl (output_point entry off width j fits hj), ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact output_grant entry (MemFrame.refl s) _ _ (by omega)

private theorem stack_write {s : State} (entry : Entry s) (i : Site) (off : Nat) (fits : off + 16 ≤ 96) :
    Granted s ⟨sitePC s.pc i, none, some ((stack s).base + BitVec.ofNat 64 off, 16)⟩ := by
  refine ⟨(exec_site entry i).1, (exec_site entry i).2, by intro _ _ h; contradiction, ?_⟩
  intro a n signature j hj
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj signature)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact ⟨.inr (offset_in (stack_valid entry) (by change off + j < 96; omega)),
    stack_grant entry [] (off + j) 1 (by omega)⟩

private theorem stack_read {s : State} (entry : Entry s) (i : Site) (off : Nat) (fits : off + 16 ≤ 96) :
    Granted s ⟨sitePC s.pc i, some ((stack s).base + BitVec.ofNat 64 off, 16), none⟩ := by
  refine ⟨(exec_site entry i).1, (exec_site entry i).2, ?_, by intro _ _ h; contradiction⟩
  intro a n signature j hj
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj signature)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact ⟨.inr (offset_in (stack_valid entry) (by change off + j < 96; omega)),
    entry.stackRead _ (by omega)⟩

private theorem prep_stack {s : State} (entry : Entry s) (e : Access) (listed : e ∈ setupTrace s) :
    Granted s e := by
  simp only [setupTrace, saveTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have saved := stack_write entry 0 0 (by decide)
    simpa only [sitePC, show BitVec.ofNat 64 (4 * (0 : Site).val) = 0#64 from rfl,
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Discv5.Bucket.ARM64.stack, stack] using saved
  · exact plain_granted entry 1
  · exact stack_write entry 2 16 (by decide)
  · exact stack_write entry 3 32 (by decide)
  · exact stack_write entry 4 48 (by decide)
  · exact stack_write entry 5 64 (by decide)
  · exact stack_write entry 6 80 (by decide)

theorem prepare_granted {s : State} (entry : Entry s) (e : Access) (listed : e ∈ prepareTrace s) :
    Granted s e := by
  unfold prepareTrace at listed
  rcases List.mem_append.mp listed with saved | body
  · exact prep_stack entry e saved
  · have lo : 25 ≤ (output s).size := by change 25 ≤ 24 + 1 + _ + _; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at body
    rcases body with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact plain_granted entry 7
    · exact plain_granted entry 8
    · exact plain_granted entry 9
    · exact plain_granted entry 10
    · exact plain_granted entry 11
    · exact plain_granted entry 12
    · exact plain_granted entry 13
    · exact local_write entry 14 16 8 (by omega)
    · exact plain_granted entry 15
    · exact local_write entry 16 0 8 (by omega)
    · exact plain_granted entry 17
    · exact local_write entry 18 8 8 (by omega)
    · exact plain_granted entry 19
    · exact local_write entry 20 24 1 lo
    · exact plain_granted entry 21
    · exact plain_granted entry 22

theorem count_granted {s : State} (entry : Entry s) (e : Access) (listed : e ∈ countTrace s) :
    Granted s e := by
  simp only [countTrace, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl
  · exact plain_granted entry 28
  · exact plain_granted entry 29
  · exact local_write entry 30 16 8 (by change 24 ≤ 24 + 1 + _ + _; omega)

theorem finish_granted {s : State} (entry : Entry s) (e : Access) (listed : e ∈ finishTrace s) :
    Granted s e := by
  simp only [finishTrace, restoreTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stack_read entry 31 80 (by decide)
  · exact stack_read entry 32 64 (by decide)
  · exact stack_read entry 33 48 (by decide)
  · exact stack_read entry 34 32 (by decide)
  · exact stack_read entry 35 16 (by decide)
  · have loaded := stack_read entry 36 0 (by decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using loaded
  · exact plain_granted entry 37

end Discv5.MsgFinish.ARM64
