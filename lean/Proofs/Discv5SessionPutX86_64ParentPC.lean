import Proofs.Discv5SessionPutX86_64ParentAdjust
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def ParentSafePC (base : Address) (e : Access) : Prop :=
  e.pc ≠ sitePC base 6 ∧ e.pc ≠ sitePC base 51 ∧
  e.pc ≠ Discv5.SessionFind.X86_64.sitePC (findTarget base) 6 ∧
  e.pc ≠ Discv5.SessionFind.X86_64.sitePC (findTarget base) 33

theorem parent_safe_site (base : Address) (site : Site) (lo : 13 ≤ site.val) (hi : site.val ≤ 50) :
    ParentSafePC base ⟨sitePC base site, 0, none, none⟩ := by
  have certificate : ∀ i : Site, 13 ≤ i.val → i.val ≤ 50 →
      (BitVec.ofNat 64 offsets[i.val]!) ≠ (BitVec.ofNat 64 offsets[6]!) ∧
      (BitVec.ofNat 64 offsets[i.val]!) ≠ (BitVec.ofNat 64 offsets[51]!) ∧
      (BitVec.ofNat 64 offsets[i.val]!) ≠ (-128#64 + BitVec.ofNat 64 Discv5.SessionFind.X86_64.offsets[6]!) ∧
      (BitVec.ofNat 64 offsets[i.val]!) ≠ (-128#64 + BitVec.ofNat 64 Discv5.SessionFind.X86_64.offsets[33]!) := by decide +kernel
  obtain ⟨a,b,c,d⟩ := certificate site lo hi
  simp only [ParentSafePC, sitePC, Discv5.SessionFind.X86_64.sitePC, findTarget]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals intro eq
  all_goals try simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc] at eq
  all_goals rw [BitVec.add_comm base _, BitVec.add_comm base _] at eq
  all_goals have e := (BitVec.add_left_inj base).mp eq
  · exact a e
  · exact b e
  · exact c e
  · exact d e

theorem selection_trace_pc (base table : Address) (slots : Nat → Discv5.SessionFind.Slot)
    (count index oldest : Nat) :
    ∀ e ∈ selectionTrace base table slots count index oldest, ParentSafePC base e := by
  induction count generalizing index oldest with
  | zero => simp [selectionTrace]
  | succ n ih =>
    intro e member
    simp only [selectionTrace, List.mem_append] at member
    rcases member with probe | later
    · simp only [publicProbeTrace, List.mem_cons, List.not_mem_nil, or_false] at probe
      rcases probe with rfl | rfl | rfl <;> simpa [ParentSafePC] using parent_safe_site base _ (by decide) (by decide)
    · split at later
      · simp at later
      · simp only [List.mem_append] at later
        rcases later with earlier | rest
        · rcases earlier with cmp | advance
          · simp only [publicCompareTrace, List.mem_cons, List.not_mem_nil, or_false] at cmp
            rcases cmp with rfl | rfl <;> simpa [ParentSafePC] using parent_safe_site base _ (by decide) (by decide)
          · simp only [publicAdvanceTrace, List.mem_cons, List.not_mem_nil, or_false] at advance
            rcases advance with rfl | rfl | rfl <;> simpa [ParentSafePC] using parent_safe_site base _ (by decide) (by decide)
        · split at rest
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at rest
            subst e; simpa [ParentSafePC] using parent_safe_site base _ (by decide) (by decide)
          · exact ih (index + 1) _ e rest

theorem selection_parent_pc (s : Cpu) :
    ∀ e ∈ selectionParentTail s, ParentSafePC s.rip e := by
  intro e member
  unfold selectionParentTail at member
  split at member
  · simp only [List.mem_append] at member
    rcases member with earlier | scan
    · rcases earlier with lookup | setup
      · simp only [lookupPublicTrace, List.mem_cons, List.not_mem_nil, or_false] at lookup
        rcases lookup with rfl | rfl | rfl <;> simpa [ParentSafePC] using parent_safe_site s.rip _ (by decide) (by decide)
      · simp only [scanSetupPublicTrace, List.mem_cons, List.not_mem_nil, or_false] at setup
        rcases setup with rfl | rfl | rfl | rfl <;> simpa [ParentSafePC] using parent_safe_site s.rip _ (by decide) (by decide)
    · exact selection_trace_pc _ _ _ _ _ _ e scan
  · simp only [lookupPublicTrace, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> simpa [ParentSafePC] using parent_safe_site s.rip _ (by decide) (by decide)

theorem classified_observe_pc (s : Cpu) {i : Instr} (h : Classified i) : (observe s i).pc = s.rip := by
  rcases h with own | find | equal | copy
  all_goals simp only [instructions, Discv5.SessionFind.X86_64.instructions,
    Discv5.Model.ByteEqual.X86_64.instructions, Discv5.Copy.X86_64.instructions,
    Discv5.Copy.X86_64.loadCounter, Discv5.Copy.X86_64.copyBytes,
    Discv5.Copy.X86_64.setResult, Discv5.Copy.X86_64.ret,
    List.mem_cons, List.not_mem_nil, or_false] at *
  all_goals repeat' rcases own with rfl | own
  all_goals repeat' rcases find with rfl | find
  all_goals repeat' rcases equal with rfl | equal
  all_goals repeat' rcases copy with rfl | copy
  all_goals first | rfl | (simp only [observe]; split <;> rfl)

theorem parent_replay_window {base stop high low : Address} {s t : Cpu} {events : List Access}
    (run : Replay base stop s events t) (clear : s.flags.df = false)
    (start : s.regs.rsp = high ∨ s.regs.rsp = low) (adjacent : low + 8#64 = high)
    (window : ∀ e ∈ events, StackWindowEvent high low e)
    (pcs : ∀ e ∈ events, ParentSafePC base e)
    (images : ∀ u prior, Replay base stop s prior u → prior.length ≤ events.length → Images base u) :
    t.regs.rsp = high ∨ t.regs.rsp = low := by
  induction run with
  | done => exact start
  | @next u v i tail live away fetched rest ih =>
    have loaded := images u [] (.done _) (by simp)
    have classified := fetched_classified loaded.1 loaded.2.1 loaded.2.2.1 fetched
    have pc := classified_observe_pc u classified
    have e := window _ (List.mem_cons_self ..)
    have pcSafe := pcs _ (List.mem_cons_self ..)
    have noAdj : ¬StackAdjustment i := by
      intro adjust
      rcases fetch_adjust_pc loaded fetched adjust with at6 | at51 | atFind6 | atFind33
      · exact pcSafe.1 (by simpa [pc] using at6)
      · exact pcSafe.2.1 (by simpa [pc] using at51)
      · exact pcSafe.2.2.1 (by simpa [pc] using atFind6)
      · exact pcSafe.2.2.2 (by simpa [pc] using atFind33)
    have next : (step i u).regs.rsp = high ∨ (step i u).regs.rsp = low := by
      cases action : stackChanging i with
      | false =>
        have stable := classified_quiet_stack u live clear classified action
        rw [stable]; exact start
      | true =>
        rcases classified_stack_effect u classified action with same | ⟨write, value⟩ | ⟨read, value⟩ | adjust
        · rw [same]; exact start
        · exact Or.inr (value.trans (e.1 _ write))
        · rcases start with highSP | lowSP
          · exact (e.2 (by rw [← highSP]; exact read)).elim
          · exact Or.inl (by rw [value, lowSP, adjacent])
        · exact (noAdj adjust).elim
    have ambient := classified_step_ambient u i live clear classified
    have nextClear : (step i u).flags.df = false := by
      have same := congrArg (fun x => x.2.2.2.2.2.1) ambient
      exact same.trans clear
    have laterImages : ∀ v prior, Replay base stop (step i u) prior v → prior.length ≤ tail.length → Images base v := by
      intro v prior path bound
      exact images v (observe u i :: prior) (.next live away fetched path) (by simpa using bound)
    exact ih nextClear next (fun e he => window e (List.mem_cons_of_mem _ he))
      (fun e he => pcs e (List.mem_cons_of_mem _ he)) laterImages

def StackStationaryEvent (high : Address) (e : Access) : Prop :=
  e.write ≠ some (high - 8#64, 8) ∧ e.read ≠ some (high, 8)

theorem parent_replay_stationary {base stop high : Address} {s t : Cpu} {events : List Access}
    (run : Replay base stop s events t) (clear : s.flags.df = false)
    (start : s.regs.rsp = high)
    (window : ∀ e ∈ events, StackStationaryEvent high e)
    (pcs : ∀ e ∈ events, ParentSafePC base e)
    (images : ∀ u prior, Replay base stop s prior u → prior.length ≤ events.length → Images base u) :
    t.regs.rsp = high := by
  induction run with
  | done => exact start
  | @next u v i tail live away fetched rest ih =>
    have loaded := images u [] (.done _) (by simp)
    have classified := fetched_classified loaded.1 loaded.2.1 loaded.2.2.1 fetched
    have pc := classified_observe_pc u classified
    have e := window _ (List.mem_cons_self ..)
    have pcSafe := pcs _ (List.mem_cons_self ..)
    have noAdj : ¬StackAdjustment i := by
      intro adjust
      rcases fetch_adjust_pc loaded fetched adjust with at6 | at51 | atFind6 | atFind33
      · exact pcSafe.1 (by simpa [pc] using at6)
      · exact pcSafe.2.1 (by simpa [pc] using at51)
      · exact pcSafe.2.2.1 (by simpa [pc] using atFind6)
      · exact pcSafe.2.2.2 (by simpa [pc] using atFind33)
    have next : (step i u).regs.rsp = high := by
      cases action : stackChanging i with
      | false => exact (classified_quiet_stack u live clear classified action).trans start
      | true =>
        rcases classified_stack_effect u classified action with same | ⟨write, value⟩ | ⟨read, value⟩ | adjust
        · exact same.trans start
        · exact (e.1 (by simpa [start] using write)).elim
        · exact (e.2 (by simpa [start] using read)).elim
        · exact (noAdj adjust).elim
    have ambient := classified_step_ambient u i live clear classified
    have nextClear : (step i u).flags.df = false := by
      have same := congrArg (fun x => x.2.2.2.2.2.1) ambient
      exact same.trans clear
    have laterImages : ∀ v prior, Replay base stop (step i u) prior v → prior.length ≤ tail.length → Images base v := by
      intro v prior path bound
      exact images v (observe u i :: prior) (.next live away fetched path) (by simpa using bound)
    exact ih nextClear next (fun e he => window e (List.mem_cons_of_mem _ he))
      (fun e he => pcs e (List.mem_cons_of_mem _ he)) laterImages
end Discv5.SessionPut.X86_64
