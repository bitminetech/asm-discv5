import Proofs.Discv5CandidateInsertARM64MoveGrants

namespace Discv5.CandidateInsert.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in read_from_byte_grants)

private def CloserSite (base : Address) (e : Discv5.Model.Closer.ARM64.Observation) : Prop :=
  ∃ i : Fin 17, e.1 = Discv5.Model.Closer.ARM64.sitePC base i

private theorem closer_loop_sites (base a b target : Address) (left right : Nat → BitVec 64) (index rounds : Nat) :
    ∀ e ∈ Discv5.Model.Closer.ARM64.loopTrace base a b target left right index rounds, CloserSite base e := by
  induction rounds generalizing index with
  | zero =>
    intro e listed
    simp only [Discv5.Model.Closer.ARM64.loopTrace, Discv5.Model.Closer.ARM64.equalTrace,
      List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact ⟨13, rfl⟩
    · exact ⟨14, rfl⟩
  | succ rounds ih =>
    intro e listed
    rw [Discv5.Model.Closer.ARM64.loopTrace, List.mem_append] at listed
    rcases listed with first | rest
    · simp only [Discv5.Model.Closer.ARM64.scanTrace, List.mem_cons, List.not_mem_nil, or_false] at first
      rcases first with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨6, rfl⟩
      · exact ⟨7, rfl⟩
      · exact ⟨8, rfl⟩
      · exact ⟨9, rfl⟩
    · split at rest
      · rcases List.mem_append.mp rest with step | next
        · simp only [Discv5.Model.Closer.ARM64.advanceTrace, List.mem_cons, List.not_mem_nil, or_false] at step
          rcases step with rfl | rfl | rfl
          · exact ⟨10, rfl⟩
          · exact ⟨11, rfl⟩
          · exact ⟨12, rfl⟩
        · exact ih (index+1) e next
      · simp only [Discv5.Model.Closer.ARM64.unequalTrace, List.mem_cons, List.not_mem_nil, or_false] at rest
        rcases rest with rfl | rfl
        · exact ⟨15, rfl⟩
        · exact ⟨16, rfl⟩

private theorem closer_sites (base a b target : Address) (memory : Memory)
    {e : Discv5.Model.Closer.ARM64.Observation}
    (listed : e ∈ Discv5.Model.Closer.ARM64.callTrace base a b target memory) : CloserSite base e := by
  rw [Discv5.Model.Closer.ARM64.callTrace, List.mem_cons] at listed
  rcases listed with rfl | rest
  · exact ⟨0, by simp [Discv5.Model.Closer.ARM64.sitePC]⟩
  · exact closer_loop_sites _ _ _ _ _ _ _ _ _ rest

theorem closer_grants {s : State} (entry : Entry s) {index : Nat} (bounded : index < capacity) :
    GrantedTrace s (canonicalCloserTrace s index) := by
  apply GrantedTrace.cons (grant_event entry 29)
  intro e listed
  obtain ⟨step, observed, rfl⟩ := List.mem_map.mp listed
  obtain ⟨site, pc⟩ := closer_sites _ _ _ _ _ observed
  have permit := entry.closerImage site
  have exec : s.mem.canExec step.1 4 = true := pc.symm ▸ permit.2.1
  have linked : closerCode s.pc ∈ code s.pc := by simp [code, closerCode]
  refine ⟨exec, ?_, ?_, fun _ _ invalid => by contradiction⟩
  · intro i inside
    refine ⟨closerCode s.pc, linked, ?_⟩
    change (closerCode s.pc).Contains (step.1 + BitVec.ofNat 64 i)
    rw [pc, Discv5.Model.Closer.ARM64.sitePC, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in (entry.codeValid _ linked) (by
      change 4*site.val+i < 68
      have limit := site.isLt
      omega)
  · intro a n reading
    change step.2 = some (a, n) at reading
    have read := List.mem_filterMap.mpr ⟨step, observed, reading⟩
    obtain ⟨i, width, address⟩ := Discv5.Model.Closer.ARM64.callTrace_reads _ _ _ _ _ (a, n) read
    have bytes : ∀ j < n, readLoan s (a + BitVec.ofNat 64 j) := by
      intro j limit
      rcases address with left | right | target
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj left
        refine Or.inl (Or.inr (Or.inr ?_))
        rw [Discv5.Model.Closer.ARM64.offset, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact offset_in entry.nodeValid (by change 8*i+j < 104; omega)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj right
        refine Or.inr (Or.inl ?_)
        rw [Discv5.Model.Closer.ARM64.offset, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact slot_in_lookup entry bounded (by omega)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj target
        refine Or.inr (Or.inl ?_)
        rw [Discv5.Model.Closer.ARM64.offset, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact offset_in entry.lookupValid (by change 8*i+j < 1848; omega)
    exact ⟨read_from_byte_grants _ _ _ (fun j hi => read_loan_byte entry _ (bytes j hi)), bytes⟩

private theorem order_test_grants {s : State} (entry : Entry s) : GrantedTrace s (orderTestTrace s) :=
  .cons (grant_event entry 22) (.cons (grant_event entry 23) (by simp [GrantedTrace]))

private theorem order_round_grants {s : State} (entry : Entry s) {index : Nat} (bound : index < capacity) :
    GrantedTrace s (orderRoundTrace s index) := by
  have prep : GrantedTrace s (prepareCloserTrace s) := by
    intro e seen
    simp only [prepareCloserTrace, List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl | rfl
    all_goals exact grant_event entry _
  have tail : GrantedTrace s (finishProbeTrace s index) := by
    apply GrantedTrace.cons (grant_event entry 30)
    by_cases chosen : nearerAt s index = true
    · simp [chosen, GrantedTrace]
    · simpa only [if_neg chosen] using
        (GrantedTrace.cons (grant_event entry 31) (.cons (grant_event entry 32) (by simp [GrantedTrace])))
  exact (order_test_grants entry).append (prep.append ((closer_grants entry bound).append tail))

theorem order_grants {s : State} (entry : Entry s) (i n : Nat) (remaining : i+n ≤ count s) :
    GrantedTrace s (canonicalOrderTrace s i n) := by
  induction n generalizing i with
  | zero => exact order_test_grants entry
  | succ n ih =>
    unfold canonicalOrderTrace
    have cap := entry.countLimit
    apply (order_round_grants entry (by omega)).append
    split
    · simp [GrantedTrace]
    · exact ih (i+1) (by omega)

theorem order_tail_grants {s : State} (entry : Entry s) : GrantedTrace s (orderTailTrace s) := by
  have gate : GrantedTrace s [event s.pc 33, event s.pc 34] :=
    .cons (grant_event entry 33) (.cons (grant_event entry 34) (by simp [GrantedTrace]))
  unfold orderTailTrace
  apply (((order_setup_grants entry).append (order_grants entry 0 (count s) (by omega))).append gate).append
  split
  · exact installation_grants entry (by assumption)
  · exact rejection_grants entry

end Discv5.CandidateInsert.ARM64
