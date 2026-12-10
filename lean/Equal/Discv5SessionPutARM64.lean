import Requirements.Discv5SessionPutARM64Boundary
import Proofs.Discv5SessionPutARM64StackComplete
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
open Discv5.SessionPut.ExpectedARM64
set_option maxRecDepth 16384

theorem completed_unique {base stop : Address} {s t u : State} {xs ys : List Access}
    (first : Replay base stop s xs t) (atFirst : t.pc = stop)
    (second : Replay base stop s ys u) (atSecond : u.pc = stop) : t = u ∧ xs = ys := by
  apply replay_same_length first second
  have a := replay_bounded_by_stop first second atSecond
  have b := replay_bounded_by_stop second first atFirst
  omega

theorem write_return_running {base stop : Address} {s t : State} {events : List Access}
    (ready : WriteReady base stop s) (live : s.status = .Running)
    (pc : s.pc = sitePC base (43 : Site)) (run : Replay base stop s events t)
    (eq : events = writeEvents base s) : t.status = .Running := by
  obtain ⟨second,counter,clock,marker,saved⟩ := write_stage_loans s ready.rd2 ready.rd3 ready.wr2 ready.wr3 ready.counter ready.clock ready.marker ready.saved
  obtain ⟨trace,z,other,traceEq,_,_,_,status,_⟩ := keys_counter_marker_return_trace ready.loaded live pc ready.stops ready.rd0 ready.rd1 ready.wr0 ready.wr1 second counter clock marker ready.separate ready.aligned saved
  have same : z = t := (replay_same_length other run (by rw [traceEq,eq])).1
  exact same ▸ status.trans live

theorem completed_running {base stop : Address} {s t : State} {events : List Access}
    (policy : Discv5.SessionPut.ExpectedARM64.EntryPolicy base stop s)
    (done : Completed base stop s t events) : t.status = .Running := by
  have h := expected_entry_to_policy policy
  have pub : EntryPublicEq base s s := by
    constructor
    · constructor <;> intros <;> rfl
    all_goals rfl
  obtain ⟨trace,z,_,run,_,loans,atStop,_⟩ := entry_policy_event_execution h h pub
  obtain ⟨eqState,eqTrace⟩ := completed_unique run atStop done.1 done.2
  subst z
  obtain ⟨ta,tb,wa,wb,head,mid,tail,eq,ra,rb,ma,mb,pcta,pctb,tx0,tx1,tx2,ea,eb,prior,copies,tailEq,tailEqB,readyA,readyB,pcwa,_,liveWA,_⟩ := loans
  exact write_return_running readyA liveWA pcwa ea tailEq

theorem completed_platform18 {base stop : Address} {s t : State} {events : List Access}
    (policy : Discv5.SessionPut.ExpectedARM64.EntryPolicy base stop s)
    (done : Completed base stop s t events) : t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18) := by
  have h := expected_entry_to_policy policy
  have pub : EntryPublicEq base s s := by
    constructor
    · constructor <;> intros <;> rfl
    all_goals rfl
  obtain ⟨trace,z,_,run,_,loans,atStop,_⟩ := entry_policy_event_execution h h pub
  obtain ⟨eqState,_⟩ := completed_unique run atStop done.1 done.2
  subst z
  exact (entry_loans_classified h loans).platform18

theorem expected_complete_facts {base stop : Address} {s t : State} {events : List Access}
    (policy : Discv5.SessionPut.ExpectedARM64.EntryPolicy base stop s)
    (done : Completed base stop s t events) :
    SlotEffect s t ∧ ABI s t ∧ Frame s t ∧
      ∀ e ∈ events, ∀ p w, e.write = some (p,w) → ∀ i < w,
        Discv5.SessionPut.ExpectedARM64.WriteRegion base s (p+BitVec.ofNat 64 i) := by
  have h := expected_entry_to_policy policy
  have pub : EntryPublicEq base s s := by
    constructor
    · constructor <;> intros <;> rfl
    all_goals rfl
  obtain ⟨trace,z,_,run,_,facts,_,loans,atStop,_,_,_⟩ := entry_policy_equal_events h h pub
  obtain ⟨eqState,eqTrace⟩ := completed_unique run atStop done.1 done.2
  subst z
  subst trace
  refine ⟨entry_facts_expected_slot facts,entry_facts_expected_abi facts,entry_facts_expected_frame facts,?_⟩
  intro e he p w write i hi
  simpa [Discv5.SessionPut.ExpectedARM64.WriteRegion, EntryWriteRegion,
    Discv5.SessionPut.ExpectedARM64.findEntryProxy, findEntryProxy,
    Discv5.SessionPut.ExpectedARM64.selectedAtEntry, selectedAtEntry] using
    entry_trace_write_regions loans e he p w write i hi

theorem expected_completed_access_regions {base stop : Address} {s t : State} {events : List Access}
    (policy : Discv5.SessionPut.ExpectedARM64.EntryPolicy base stop s)
    (done : Completed base stop s t events) :
    ∀ e ∈ events,
      (∀ j < 4, Discv5.SessionPut.ExpectedARM64.Protected base s (e.pc+BitVec.ofNat 64 j)) ∧
      (∀ p w, (e.read = some (p,w) ∨ e.write = some (p,w)) → ∀ i < w,
        Discv5.SessionPut.ExpectedARM64.DataRegion base s (p+BitVec.ofNat 64 i)) := by
  have h := expected_entry_to_policy policy
  have pub : EntryPublicEq base s s := by
    constructor
    · constructor <;> intros <;> rfl
    all_goals rfl
  obtain ⟨trace,z,_,run,_,loans,atStop,_⟩ := entry_policy_event_execution h h pub
  obtain ⟨eqState,eqTrace⟩ := completed_unique run atStop done.1 done.2
  subst trace
  intro e he
  constructor
  · intro j hj
    by_cases hp : Discv5.SessionPut.ExpectedARM64.Protected base s (e.pc+BitVec.ofNat 64 j)
    · exact hp
    · exact False.elim ((expected_trace_peer_separate h.pc loans hp e he).1 j hj rfl)
  · intro p w access i hi
    simpa [Discv5.SessionPut.ExpectedARM64.DataRegion, EntryDataRegion, FirstCopyDataRegion,
      SecondCopyDataRegion, ScanEntryDataRegion, EntryTailDataRegion,
      Discv5.SessionPut.ExpectedARM64.scanSlot, scanSlot,
      Discv5.SessionPut.ExpectedARM64.findEntryProxy, findEntryProxy,
      Discv5.SessionPut.ExpectedARM64.selectedAtEntry, selectedAtEntry] using
      entry_trace_data_regions loans e he p w access i hi

theorem expected_termination {base stop : Address} {s : State}
    (policy : Discv5.SessionPut.ExpectedARM64.EntryPolicy base stop s) : ∃ t events,
    Completed base stop s t events ∧ events.length ≤ 123269 ∧
    (∀ u xs, Replay base stop s xs u → xs.length ≤ 123269) ∧
    (∀ u xs, Replay base stop s xs u → xs.length < events.length →
      ∃ i, u.status = .Running ∧ u.pc ≠ stop ∧ (program base).fetchMem u.mem u.pc = some i) := by
  have h := expected_entry_to_policy policy
  obtain ⟨trace,z,run,atStop,len,bound⟩ := entry_policy_ordinal_bound h
  obtain ⟨z2,events,run2,facts⟩ := entry_policy_execution h
  have at2 : z2.pc = stop := facts.1.trans policy.returnStop
  obtain ⟨stateEq,traceEq⟩ := completed_unique run atStop run2 at2
  refine ⟨z,trace,⟨run,atStop⟩,len,bound,?_⟩
  intro u xs prior short
  exact facts.2.2.2.2.2.1 u xs prior (traceEq ▸ short)

theorem expected_public_completed {base stop : Address} {a b ta tb : State} {xs ys : List Access}
    (ha : Discv5.SessionPut.ExpectedARM64.EntryPolicy base stop a)
    (hb : Discv5.SessionPut.ExpectedARM64.EntryPolicy base stop b)
    (pub : PublicInputs a b) (da : Completed base stop a ta xs) (db : Completed base stop b tb ys) :
    xs = ys ∧ ta.readReg64 .x0 = tb.readReg64 .x0 ∧ Frame a ta ∧ Frame b tb := by
  obtain ⟨trace,za,zb,ra,rb,fa,fb,aa,ab,ma,mb,loans,sa,sb,ret,prefixEq,rest⟩ := entry_policy_expected_public ha hb pub
  obtain ⟨ea,exa⟩ := completed_unique ra sa da.1 da.2
  obtain ⟨eb,exb⟩ := completed_unique rb sb db.1 db.2
  subst za; subst zb; subst xs; subst ys
  exact ⟨rfl,ret,ma,mb⟩

theorem _root_.ARM64.discv5_session_put.equal : Equal Discv5.SessionPut.ExpectedARM64.requirements := by
  constructor
  · intro base stop s t events entry done; exact (expected_complete_facts entry done).1
  · intro base stop s t events entry done; exact ⟨completed_running entry done,completed_platform18 entry done,(expected_complete_facts entry done).2.1⟩
  · intro base stop s t events entry done
    have h := expected_complete_facts entry done
    refine ⟨h.2.2.1,?_,?_,?_⟩
    · intro e he
      exact ⟨(expected_completed_access_regions entry done e he).1,
        (expected_completed_access_regions entry done e he).2,h.2.2.2 e he⟩
    · intro u prior i segment inside fetch
      have pol := expected_entry_to_policy entry
      have pub : EntryPublicEq base s s := by
        constructor
        · constructor <;> intros <;> rfl
        all_goals rfl
      obtain ⟨trace,z,_,run,_,loans,atStop,_⟩ := entry_policy_event_execution pol pol pub
      obtain ⟨eqState,_⟩ := completed_unique run atStop done.1 done.2
      subst z
      have suffix := (entry_loans_classified pol loans).suffix atStop segment
      generalize heq : trace.drop prior.length = remaining at suffix
      cases suffix with
      | done => exact (inside atStop).elim
      | @next current final j tail live away fetched member supported agree rest =>
        have eq : j = i := Option.some.inj (fetched.symm.trans fetch)
        subst i
        exact ⟨supported,fetch_exec_grant fetched,
          actual_step_grants base u j (replay_starts_running rest.replay (completed_running entry done))⟩
    · intro u prior segment
      have lower := entry_stack_lower entry
      have lower96 : 96 ≤ s.sp.toNat := by omega
      have sub1 : (s.sp-96#64).toNat = s.sp.toNat-96 := by
        rw [BitVec.toNat_sub_of_le lower96]; rfl
      have lower2 : 96 ≤ (s.sp-96#64).toNat := by rw [sub1]; omega
      have sub2 : ((s.sp-96#64)-96#64).toNat = s.sp.toNat-192 := by
        rw [BitVec.toNat_sub_of_le lower2,sub1]; simp; omega
      rcases entry_all_prefix_stack (expected_entry_to_policy entry) segment with hsp|hsp|hsp
      · rw [hsp]; omega
      · rw [hsp,sub1]; omega
      · rw [hsp,sub2]; omega
  · intro base stop s entry; exact expected_termination entry
  · intro base stop s t events entry done peer outside u prior segment byte
    obtain ⟨trace,z,run,atStop,peerRun⟩ := expected_peer_at_any_prefix entry outside
    obtain ⟨eqState,eqTrace⟩ := completed_unique run atStop done.1 done.2
    subst z; subst trace
    exact peerRun u prior segment byte
  · intro base stop a b ha hb pub ua ub xs ys ra rb len
    obtain ⟨trace,ta,tb,r1,r2,fa,fb,aa,ab,ma,mb,loans,sa,sb,ret,prefixEq,rest⟩ := entry_policy_expected_public ha hb pub
    exact prefixEq ua ub xs ys ra rb len
  · intro base stop a b ta tb xs ys ha hb pub da db
    exact expected_public_completed ha hb pub da db
  · intro charge base stop a b ta tb xs ys ha hb pub da db
    rw [(expected_public_completed ha hb pub da db).1]
  · intro base stop s t events entry done
    have h := expected_complete_facts entry done
    refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
    have pol := expected_entry_to_policy entry
    have pub : EntryPublicEq base s s := by
      constructor
      · constructor <;> intros <;> rfl
      all_goals rfl
    obtain ⟨trace,z,_,run,_,loans,atStop,_⟩ := entry_policy_event_execution pol pol pub
    obtain ⟨eqState,eqTrace⟩ := completed_unique run atStop done.1 done.2
    subst z
    exact (entry_loans_classified pol loans).extended
end Discv5.SessionPut.ARM64
