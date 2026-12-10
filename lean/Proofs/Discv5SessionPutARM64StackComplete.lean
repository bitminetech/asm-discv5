import Proofs.Discv5SessionPutARM64StackPhases
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 16384

theorem entry_all_prefix_stack {base stop : Address} {s u : State} {prior : List Access}
    (policy : EntryPolicy base stop s) (segment : Replay base stop s prior u) :
    u.sp = s.sp ∨ u.sp = s.sp-96#64 ∨ u.sp = (s.sp-96#64)-96#64 := by
  have pub : EntryPublicEq base s s := by
    constructor
    · constructor <;> intros <;> rfl
    all_goals rfl
  obtain ⟨trace,z,_,run,_,loans,atStop,_⟩ := entry_policy_event_execution policy policy pub
  obtain ⟨z2,events,run2,facts⟩ := entry_policy_execution policy
  have at2 : z2.pc = stop := facts.1.trans policy.returnStop
  have lengths : trace.length = events.length := by
    have a := replay_bounded_by_stop run run2 at2
    have b := replay_bounded_by_stop run2 run atStop
    omega
  have same := (replay_same_length run run2 lengths).1
  have finalSP : z.sp = s.sp := same ▸ facts.2.1
  obtain ⟨ta,tb,wa,wb,head,mid,tail,eq,ra,rb,ma,mb,pcta,pctb,tx0,tx1,tx2,ea,eb,prior,copies,tailEq,tailEqB,readyA,readyB,pcwa,_,liveWA,_,key1,key2,slot,ctx,spwa⟩ := loans
  obtain ⟨va,vb,ua,ub,head1,mid1,tail1,eq1,rva,rvb,pcva,pcvb,vx0,vx1,vx2,mva,mvb,eua,eub,imageUA,find,first,setup1⟩ := prior
  obtain ⟨fa,fb,head0,tail0,eq0,rfa,rfb,headEq,pcfa,pcfb,spfa,_,_,_,_,findEntry,_,imageFA,liveFA,find,_⟩ := find
  obtain ⟨sa,sb,xa,part,scan,setup,et,ep,imageSA,⟨q,selectRun⟩,doneA,doneB,grants,selectA,selectB,selectRead,scanLen,setupEq⟩ := find
  obtain ⟨ca,cb,caeq,cbeq,grantA,grantB,firstEntry,firstDone,imageVA,liveVA⟩ := first
  obtain ⟨da,db,daeq,dbeq,grantC,grantD,secondEntry,secondDone,imageTA,liveTA⟩ := copies
  have findStop : ¬Discv5.SessionFind.ARM64.CodeRegion (linkedFind fa) stop := by
    simpa [linkedFind,findEntryProxy,Discv5.SessionFind.ARM64.CodeRegion,State.setPC,State.writeReg64,pcfa,spfa] using policy.findStopOriginal
  obtain ⟨_,_,branch,_,_⟩ := find_call_equal imageFA liveFA pcfa (pcfa ▸ policy.stops 15 (by decide)) findEntry
  have fc := find_call_classified imageFA liveFA pcfa (pcfa ▸ policy.stops 15 (by decide)) findEntry doneA findStop
  have sc : PatchClassified base stop sa part q := by
    rw [ep] at selectRun ⊢
    exact select_setup_classified selectRun imageSA selectA setupEq
  have p0 : Replay base stop s (prologueEvents s base ++ argEvents base 0 8) fa := by simpa [headEq] using rfa
  have eventEq : (prologueEvents s base ++ argEvents base 0 8) ++ ([observe fa (.bl (-236))] ++ xa) ++ part = head1 := by rw [eq0,headEq,et]; simp [List.append_assoc]
  have tmp := (p0.append fc.replay).append sc.replay
  have qva : q = va := (replay_same_length tmp rva (by rw [eventEq])).1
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
  have finish : PatchClassified base stop wa (writeEvents base wa) z := by
    rw [tailEq] at ea
    exact write_replay_classified readyA ea
  have main : PatchClassified base stop sa (part ++ mid1 ++ tail1 ++ mid) wa := by
    rw [caeq,daeq]
    exact ((sc.append fc1).append prep).append fc2
  have safe : ∀ e ∈ part ++ mid1 ++ tail1 ++ mid, Nonpair e := by
    rw [ep,caeq,daeq]
    exact parent_middle_nonpair selectA setupEq setup1 firstDone.1 secondDone.1
  have esp : (linkedFind fa).sp = s.sp-96#64 := by simpa [linkedFind,State.setPC,State.writeReg64,Discv5.Bucket.ARM64.stack] using spfa
  have wsp : wa.sp = s.sp-96#64 := by simpa [Discv5.Bucket.ARM64.stack] using spwa
  obtain ⟨ka,kb,sa72,sa88⟩ := parent_write_separation policy wsp key1 key2 slot
  exact parent_phases_stack policy p0 branch esp findEntry doneA findStop main safe wsp finish finalSP atStop ka kb sa72 sa88 segment
end Discv5.SessionPut.ARM64
