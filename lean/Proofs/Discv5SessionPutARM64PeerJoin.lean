import Proofs.Discv5SessionPutARM64CallClassified
import Proofs.Discv5SessionPutARM64PolicyBound
import Requirements.Discv5SessionPutARM64Boundary
import Proofs.Discv5SessionPutARM64ExpectedBridge
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 16384

theorem find_call_classified {base stop : Address} {s t : State} {events : List Access}
    (loaded : ImageLoaded base s.mem) (live : s.status = .Running)
    (pc : s.pc = sitePC base (15 : Site)) (away : s.pc ≠ stop)
    (entry : Discv5.SessionFind.ARM64.Entry (linkedFind s))
    (done : Discv5.SessionFind.ARM64.Completed (linkedFind s) t events)
    (outside : ¬Discv5.SessionFind.ARM64.CodeRegion (linkedFind s) stop) :
    PatchClassified base stop s ([observe s (.bl (-236))] ++ events) t := by
  obtain ⟨_,_,branch,_,_⟩ := find_call_equal loaded live pc away entry
  exact (parent_single_classified branch 15 loaded pc).append (checked_find_classified entry done outside)

theorem select_setup_classified {base stop table scratch : Address} {s t : State} {scan setup : List Access}
    (run : Replay base stop s (scan ++ setup) t) (loaded : ImageLoaded base s.mem)
    (loans : ∀ e ∈ scan, SelectLoan base table scratch e)
    (setupEq : setup = [⟨sitePC base (35 : Site),none,none⟩,⟨sitePC base (36 : Site),none,none⟩,⟨sitePC base (37 : Site),none,none⟩]) :
    PatchClassified base stop s (scan ++ setup) t := by
  apply (classify_parent_no_write run loaded ?_ ?_).1
  · intro e he
    rcases List.mem_append.mp he with h | h
    · exact (loans e h).1
    · rw [setupEq] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact ⟨35,rfl⟩
      · exact ⟨36,rfl⟩
      · exact ⟨37,rfl⟩
  · intro e he
    rcases List.mem_append.mp he with h | h
    · exact (loans e h).2.1
    · rw [setupEq] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> rfl

theorem PatchClassified.replay {base stop : Address} {s t : State} {events : List Access}
    (run : PatchClassified base stop s events t) : Replay base stop s events t := by
  induction run with
  | done => exact .done _
  | next live away fetch _ _ _ _ ih => exact .next live away fetch ih

theorem entry_loans_classified {base stop : Address} {a b za zb : State} {trace : List Access}
    (policy : EntryPolicy base stop a) (loans : EntryEventLoans base stop a b trace za zb) :
    PatchClassified base stop a trace za := by
  obtain ⟨ta,tb,wa,wb,head,mid,tail,eq,ra,rb,ma,mb,pcta,pctb,tx0,tx1,tx2,ea,eb,prior,copies,tailEq,tailEqB,readyA,readyB,_,_,_,_⟩ := loans
  obtain ⟨va,vb,ua,ub,head1,mid1,tail1,eq1,rva,rvb,pcva,pcvb,vx0,vx1,vx2,mva,mvb,eua,eub,imageUA,find,first,setup1⟩ := prior
  obtain ⟨fa,fb,head0,tail0,eq0,rfa,rfb,headEq,pcfa,pcfb,spfa,_,_,_,_,findEntry,_,imageFA,liveFA,find,_⟩ := find
  obtain ⟨sa,sb,xa,part,scan,setup,et,ep,imageSA,⟨q,selectRun⟩,doneA,doneB,grants,selectA,selectB,selectRead,scanLen,setupEq⟩ := find
  obtain ⟨ca,cb,caeq,cbeq,grantA,grantB,firstEntry,firstDone,imageVA,liveVA⟩ := first
  obtain ⟨da,db,daeq,dbeq,grantC,grantD,secondEntry,secondDone,imageTA,liveTA⟩ := copies
  obtain ⟨p,pref,_⟩ := entry_to_find_classified policy.loaded policy.running policy.pc (fun i hi => policy.stops i (by omega)) policy.lower policy.aligned policy.separate policy.writable
  have pfa : p = fa := (replay_same_length pref.replay rfa (by rw [headEq])).1
  subst p
  have findStop : ¬Discv5.SessionFind.ARM64.CodeRegion (linkedFind fa) stop := by
    simpa [linkedFind,findEntryProxy,Discv5.SessionFind.ARM64.CodeRegion,State.setPC,State.writeReg64,pcfa,spfa] using policy.findStopOriginal
  have fc := find_call_classified imageFA liveFA pcfa (pcfa ▸ policy.stops 15 (by decide)) findEntry doneA findStop
  have sc : PatchClassified base stop sa part q := by
    rw [ep] at selectRun ⊢
    exact select_setup_classified selectRun imageSA selectA setupEq
  have initial := (pref.append fc).append sc
  have eventEq : (prologueEvents a base ++ argEvents base 0 8) ++ ([observe fa (.bl (-236))] ++ xa) ++ part = head1 := by rw [eq0,headEq,et]; simp [List.append_assoc]
  have qva : q = va := (replay_same_length initial.replay rva (by rw [eventEq])).1
  subst q
  have fc1 := first_copy_call_classified imageVA liveVA pcva (pcva ▸ policy.stops 38 (by decide)) firstEntry firstDone (by simpa [State.setPC,State.writeReg64,pcva] using policy.copyStop)
  have prep : PatchClassified base stop ua tail1 ta := by
    apply (classify_parent_no_write eua imageUA ?_ ?_).1
    · intro e he; rw [setup1] at he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨39,rfl⟩
      · exact ⟨40,rfl⟩
      · exact ⟨41,rfl⟩
    · intro e he; rw [setup1] at he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl | rfl <;> rfl
  have fc2 := second_copy_call_classified imageTA liveTA pcta (pcta ▸ policy.stop42) secondEntry secondDone (by simpa [State.setPC,State.writeReg64,pcta] using policy.copyStop2)
  have finish : PatchClassified base stop wa tail za := by
    rw [tailEq] at ea ⊢
    exact write_replay_classified readyA ea
  rw [eventEq] at initial
  rw [eq,eq1,caeq,daeq]
  simpa [List.append_assoc] using (((initial.append fc1).append prep).append fc2).append finish

/-- Any permitted peer byte may change after any fetched prefix of the actual call. -/
theorem entry_policy_peer_at_any_prefix {base stop peer : Address} {s : State}
    (policy : EntryPolicy base stop s) (outside : ¬EntryProtected base s peer) :
    ∃ trace t, Replay base stop s trace t ∧ t.pc = stop ∧
      ∀ u prior, Replay base stop s prior u → ∀ byte : BitVec 8,
        Replay base stop (Discv5.SetEndpoint.ARM64.patch u peer byte) (trace.drop prior.length)
          (Discv5.SetEndpoint.ARM64.patch t peer byte) := by
  have pub : EntryPublicEq base s s := by
    constructor
    · constructor <;> intros <;> rfl
    all_goals rfl
  obtain ⟨trace,t,_,run,_,loans,atStop,_⟩ := entry_policy_event_execution policy policy pub
  have classified := entry_loans_classified policy loans
  refine ⟨trace,t,run,atStop,?_⟩
  intro u prior segment byte
  exact entry_classified_peer_at_prefix byte policy.pc loans classified atStop segment outside

theorem expected_trace_peer_separate {base stop peer : Address} {a b za zb : State} {trace : List Access}
    (pc : a.pc = sitePC base (0 : Site)) (loans : EntryEventLoans base stop a b trace za zb)
    (outside : ¬Discv5.SessionPut.ExpectedARM64.Protected base a peer) :
    ∀ e ∈ trace, Discv5.SetEndpoint.ARM64.PeerSeparate peer e := by
  intro e he
  have code : ∀ j < 4, Discv5.SessionPut.ExpectedARM64.Protected base a (e.pc+BitVec.ofNat 64 j) := by
    intro j hj
    rcases entry_trace_code pc loans e he with caller | child | copy
    · obtain ⟨k,eq⟩ := caller
      exact Or.inr (Or.inl ⟨k,j,hj,by rw [eq]⟩)
    · exact Or.inr (Or.inr (Or.inl (child j hj)))
    · exact Or.inr (Or.inr (Or.inr (copy j hj)))
  have data : ∀ p w, (e.read = some (p,w) ∨ e.write = some (p,w)) → ∀ j < w,
      Discv5.SessionPut.ExpectedARM64.Protected base a (p+BitVec.ofNat 64 j) := by
    intro p w access j hj
    apply Or.inl
    simpa [Discv5.SessionPut.ExpectedARM64.DataRegion, EntryDataRegion, FirstCopyDataRegion,
      SecondCopyDataRegion, ScanEntryDataRegion, EntryTailDataRegion,
      Discv5.SessionPut.ExpectedARM64.scanSlot, scanSlot,
      Discv5.SessionPut.ExpectedARM64.findEntryProxy, findEntryProxy,
      Discv5.SessionPut.ExpectedARM64.selectedAtEntry, selectedAtEntry] using
      entry_trace_data_regions loans e he p w access j hj
  refine ⟨?_,?_,?_⟩
  · intro j hj eq; exact outside (eq ▸ code j hj)
  · intro p w read j hj eq; exact outside (eq ▸ data p w (Or.inl read) j hj)
  · intro p w write j hj eq; exact outside (eq ▸ data p w (Or.inr write) j hj)

theorem expected_peer_at_any_prefix {base stop peer : Address} {s : State}
    (policy : Discv5.SessionPut.ExpectedARM64.EntryPolicy base stop s)
    (outside : ¬Discv5.SessionPut.ExpectedARM64.Protected base s peer) :
    ∃ trace t, Replay base stop s trace t ∧ t.pc = stop ∧
      ∀ u prior, Replay base stop s prior u → ∀ byte : BitVec 8,
        Replay base stop (Discv5.SetEndpoint.ARM64.patch u peer byte) (trace.drop prior.length)
          (Discv5.SetEndpoint.ARM64.patch t peer byte) := by
  have h := expected_entry_to_policy policy
  have pub : EntryPublicEq base s s := by
    constructor
    · constructor <;> intros <;> rfl
    all_goals rfl
  obtain ⟨trace,t,_,run,_,loans,atStop,_⟩ := entry_policy_event_execution h h pub
  refine ⟨trace,t,run,atStop,?_⟩
  intro u prior segment byte
  exact classified_peer_patch_at_prefix byte (entry_loans_classified h loans) atStop segment
    (expected_trace_peer_separate h.pc loans outside)
end Discv5.SessionPut.ARM64
