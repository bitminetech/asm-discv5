import Models.Discv5NodeAddARM64Contract
import Proofs.Discv5NodeAddARM64FitsPrepare

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

structure NewFitsPhase (s t : State) (enr : EthLib.Networking.Enr.Enr) : Prop where
  cursor : Cursor s (if fits (view s) (expectedEndpoint s) (selectedBucket s enr) 0 then 50 else 104) t
  sp : t.sp = privateSP s
  frame : StackFrame s t.mem
  saved : SavedFrame s t.mem
  endpoint : Discv5.ENREndpoint.ARM64.readEndpoint t.mem (endpointBase s) = expectedEndpoint s
  endpointRead : t.mem.canRead (endpointBase s) 32 = true
  header : t.readReg64 (.gpr 28) = scratchBase s
  remote : t.readReg64 (.gpr 19) = enrBase s
  record : t.readReg64 (.gpr 20) = recordBase s
  bucket : t.readReg64 (.gpr 22) = selectedBucket s enr
  permitted : (t.readReg64 .x0 != 0#64) = fits (view s) (expectedEndpoint s) (selectedBucket s enr) 0

theorem zero_iff_not_permitted (a : Address) (flag : Bool) (test : (a != 0#64) = flag) :
    a = 0#64 ↔ flag = false := by
  by_cases zero : a = 0#64
  · subst a
    simp at test
    simp [test.symm]
  · have nonzero : (a != 0#64) = true := by simp [zero]
    rw [nonzero] at test
    simp [zero,test.symm]

theorem new_fit_route_bounded_recorded {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (phase : RoutePhase s u enr) (new : findIndex s enr = none) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ NewFitsPhase s t enr ∧
      (∃ middle bucketEvents fitMiddle fitEvents,
        events = (([.caller ⟨sitePC s.pc 40,some (scratchBase s+8#64,8),none⟩,marked s 41,marked s 42] ++
          bucketEvents.map (Event.child .bucket)) ++ [43,44,45,46,47,48].map (marked s)) ++
          (fitEvents.map (Event.child .fits) ++ [marked s 49]) ∧
        Discv5.Bucket.ARM64.Completed (bucketLinked s u) middle bucketEvents ∧
        FitsSetup s (newFitsLinked s middle enr) enr 49 ∧
        Discv5.IPFits.ARM64.Completed (newFitsLinked s middle enr) fitMiddle fitEvents) ∧ events.length ≤ 90332 := by
  obtain ⟨m,head,prepared,setup,saved,remote,record,hdr,⟨bucketEvents,headEq,bucketDone⟩,headBound⟩ := new_fits_setup_bounded_recorded entry children phase new
  obtain ⟨t,events,called,at49,sp,frame,value,kept,stable,fitBound,fitDone⟩ :=
    fits_run_bounded_recorded (call:=48) entry children rfl (by decide) setup
  change (t.readReg64 .x0 != 0#64) = fits (view s) (expectedEndpoint s) (selectedBucket s enr) 0 at value
  obtain ⟨checked,next⟩ := Cursor.zeroBranch (yes:=104) (no:=50) entry at49 0 220#64 rfl (by decide) (by decide)
  have choose : (if t.readReg64 (.gpr 0) = 0#64 then (104 : Site) else 50) =
    (if fits (view s) (expectedEndpoint s) (selectedBucket s enr) 0 then 50 else 104) := by
    cases choice : fits (view s) (expectedEndpoint s) (selectedBucket s enr) 0
    · have h := (zero_iff_not_permitted _ _ value).2 choice
      exact if_pos h
    · have h : t.readReg64 (.gpr 0)≠0#64 := by
        intro z
        have denied := (zero_iff_not_permitted _ _ value).1 z
        rw [choice] at denied
        contradiction
      exact if_neg h
  have keep (reg : BitVec 5) (lo : 19≤reg.toNat) (hi : reg.toNat≤30) := kept reg lo hi
  have appropriateSaved : SavedFrame s (newFitsLinked s m enr).mem := saved
  refine ⟨_,_,prepared.append (called.append checked),⟨choose ▸ next,sp,frame,
    saved_after_find entry appropriateSaved frame stable,
    (endpoint_after_find entry stable).trans setup.endpoint,
    endpoint_read_after_child entry stable setup.endpointRead,?_,?_,?_,?_,value⟩,⟨m,bucketEvents,t,events,by rw [← headEq],bucketDone,setup,fitDone⟩,?_⟩
  · exact (keep 28 (by decide) (by decide)).trans (rfl.trans hdr)
  · exact (keep 19 (by decide) (by decide)).trans (rfl.trans remote)
  · exact (keep 20 (by decide) (by decide)).trans (rfl.trans record)
  · exact (keep 22 (by decide) (by decide)).trans
      (Discv5.Model.NodeCount.ARM64.write_same m 22 _ (sitePC s.pc 44) (by decide))

  · simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]
    omega

/-- Projection retaining the bounded new-node admission interface. -/
theorem new_fit_route_bounded {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (phase : RoutePhase s u enr) (new : findIndex s enr = none) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ NewFitsPhase s t enr ∧ events.length ≤ 90332 := by
  obtain ⟨t,events,run,phase,_,bound⟩ := new_fit_route_bounded_recorded entry children phase new
  exact ⟨t,events,run,phase,bound⟩

theorem new_fit_route {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (phase : RoutePhase s u enr) (new : findIndex s enr = none) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ NewFitsPhase s t enr := by
  obtain ⟨t,events,run,phase,_⟩ := new_fit_route_bounded entry children phase new
  exact ⟨t,events,run,phase⟩

theorem reject_new_fit {s u : State} (entry : Entry s enr) (phase : NewFitsPhase s u enr)
    (denied : fits (view s) (expectedEndpoint s) (selectedBucket s enr) 0 = false) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ t.pc=continuation s ∧ t.status=.Running ∧
      t.readReg64 .x0=0#64 ∧ StackFrame s t.mem ∧ t.sp=s.sp ∧
      (∀ r : BitVec 5, 19≤r.toNat → r.toNat≤30 → t.readReg64 (.gpr r)=s.readReg64 (.gpr r)) := by
  have atReturn := phase.cursor
  simp only [denied, Bool.false_eq_true, if_false] at atReturn
  have result := (zero_iff_not_permitted _ _ phase.permitted).2 denied
  obtain ⟨t,tail,pc,sp,live,memory,value,abi,_,_⟩ :=
    finish entry (⟨atReturn.pc,atReturn.running,phase.saved,phase.sp⟩ : AfterCursor s 104 u)
  exact ⟨t,_,tail,pc,live,value.trans result,memory.symm ▸ phase.frame,sp,abi⟩

structure KnownFitsPhase (s t : State) (i : Nat) : Prop where
  cursor : Cursor s (if fits (view s) (expectedEndpoint s)
    (((view s).slots i).bucket.zeroExtend 64) (slotAddress (view s) i) then 83 else 104) t
  sp : t.sp = privateSP s
  frame : StackFrame s t.mem
  saved : SavedFrame s t.mem
  endpoint : Discv5.ENREndpoint.ARM64.readEndpoint t.mem (endpointBase s) = expectedEndpoint s
  endpointRead : t.mem.canRead (endpointBase s) 32 = true
  remote : t.readReg64 (.gpr 19) = enrBase s
  record : t.readReg64 (.gpr 20) = recordBase s
  selection : t.readReg64 (.gpr 21) = slotAddress (view s) i
  result : t.readReg64 .x0 = slotAddress (view s) i

def knownPermitted (s : State) (i : Nat) : Bool :=
  fits (view s) (expectedEndpoint s) (((view s).slots i).bucket.zeroExtend 64) (slotAddress (view s) i)

def afterKnownTest (s u : State) (i : Nat) : State :=
  let a := Discv5.Model.NodeCount.ARM64.writeAt u 9 (u.readReg64 .x0) (sitePC s.pc 37)
  let b := Discv5.Model.NodeCount.ARM64.writeAt a 0 (slotAddress (view s) i) (sitePC s.pc 38)
  b.setPC (sitePC s.pc (if knownPermitted s i then 83 else 104))

theorem known_fit_test_bounded_recorded {s u : State} {i : Nat} (entry : Entry s enr) (cursor : Cursor s 36 u)
    (selected : u.readReg64 (.gpr 21) = slotAddress (view s) i)
    (value : (u.readReg64 .x0 != 0#64) = knownPermitted s i) :
    ∃ events, Replay s.pc (continuation s) u events (afterKnownTest s u i) ∧
      Cursor s (if knownPermitted s i then 83 else 104) (afterKnownTest s u i) ∧
      (events = [marked s 36,marked s 37,marked s 38] ∨
        events = [marked s 36,marked s 37,marked s 38,marked s 39]) ∧ events.length ≤ 4 := by
  obtain ⟨remember,at37⟩ := cursor.move (j:=37) entry 9 0 (by decide) rfl (by decide)
  let a := Discv5.Model.NodeCount.ARM64.writeAt u 9 (u.readReg64 .x0) (sitePC s.pc 37)
  have there : Cursor s 37 a := at37
  obtain ⟨selectedResult,at38⟩ := there.move (j:=38) entry 0 21 (by decide) rfl (by decide)
  have index : a.readReg64 (.gpr 21) = slotAddress (view s) i := rfl.trans selected
  rw [index] at selectedResult at38
  let b := Discv5.Model.NodeCount.ARM64.writeAt a 0 (slotAddress (view s) i) (sitePC s.pc 38)
  have here : Cursor s 38 b := at38
  obtain ⟨branched,next⟩ := Cursor.zeroBranch (yes:=104) (no:=39) entry here 9 264#64 rfl (by decide) (by decide)
  have remembered : b.readReg64 (.gpr 9) = u.readReg64 .x0 := by
    exact Discv5.Model.NodeCount.ARM64.write_same u 9 (u.readReg64 .x0) (sitePC s.pc 37) (by decide)
  rw [remembered] at branched next
  cases permitted : knownPermitted s i
  · have deny : u.readReg64 .x0=0#64 := (zero_iff_not_permitted _ _ value).2 permitted
    rw [if_pos deny] at branched next
    have stop : afterKnownTest s u i = b.setPC (sitePC s.pc 104) := by
      unfold afterKnownTest
      rw [permitted]
      rfl
    exact ⟨_,stop.symm ▸ remember.append (selectedResult.append branched),
      by simpa only [permitted,Bool.false_eq_true,if_false,stop] using next,Or.inl rfl,by simp⟩
  · have allow : u.readReg64 .x0≠0#64 := by
      intro zero
      have contra := (zero_iff_not_permitted _ _ value).1 zero
      rw [permitted] at contra
      contradiction
    rw [if_neg allow] at branched next
    obtain ⟨jumped,at83⟩ := next.jump (j:=83) entry 176#64 rfl (by decide)
    have stop : afterKnownTest s u i = (b.setPC (sitePC s.pc 39)).setPC (sitePC s.pc 83) := by
      unfold afterKnownTest
      rw [permitted]
      rfl
    exact ⟨_,stop.symm ▸ remember.append (selectedResult.append (branched.append jumped)),
      by simpa only [permitted,if_true,stop] using at83,Or.inr rfl,by simp⟩

/-- Projection retaining the bounded post-admission test interface. -/
theorem known_fit_test_bounded {s u : State} {i : Nat} (entry : Entry s enr) (cursor : Cursor s 36 u)
    (selected : u.readReg64 (.gpr 21) = slotAddress (view s) i)
    (value : (u.readReg64 .x0 != 0#64) = knownPermitted s i) :
    ∃ events, Replay s.pc (continuation s) u events (afterKnownTest s u i) ∧
      Cursor s (if knownPermitted s i then 83 else 104) (afterKnownTest s u i) ∧ events.length ≤ 4 := by
  obtain ⟨events,run,phase,_,bound⟩ := known_fit_test_bounded_recorded entry cursor selected value
  exact ⟨events,run,phase,bound⟩

theorem known_fit_test {s u : State} {i : Nat} (entry : Entry s enr) (cursor : Cursor s 36 u)
    (selected : u.readReg64 (.gpr 21) = slotAddress (view s) i)
    (value : (u.readReg64 .x0 != 0#64) = knownPermitted s i) :
    ∃ events, Replay s.pc (continuation s) u events (afterKnownTest s u i) ∧
      Cursor s (if knownPermitted s i then 83 else 104) (afterKnownTest s u i) := by
  obtain ⟨events,run,phase,_⟩ := known_fit_test_bounded entry cursor selected value
  exact ⟨events,run,phase⟩

theorem known_fit_route_bounded_recorded {s u : State} {i : Nat} (entry : Entry s enr) (children : CheckedChildren)
    (phase : RoutePhase s u enr) (known : findIndex s enr = some i)
    (fresh : ((view s).slots i).sequence.toNat < enr.seq.toNat) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ KnownFitsPhase s t i ∧
      (∃ middle childEvents tail, events = knownFitsEvents s i ++ (childEvents.map (Event.child .fits) ++ tail) ∧
        Discv5.IPFits.ARM64.Completed (knownFitsLinked s u enr i) middle childEvents ∧
        (tail = [marked s 36,marked s 37,marked s 38] ∨
          tail = [marked s 36,marked s 37,marked s 38,marked s 39])) ∧ events.length ≤ 90277 := by
  obtain ⟨prepared,setup⟩ := known_fits_setup entry phase known fresh
  obtain ⟨t,events,called,at36,sp,frame,value,kept,stable,bound,done⟩ :=
    fits_run_bounded_recorded (call:=35) entry children rfl (by decide) setup
  change (t.readReg64 .x0 != 0#64) = knownPermitted s i at value
  have keep (reg : BitVec 5) (lo : 19≤reg.toNat) (hi : reg.toNat≤30) := kept reg lo hi
  have selection : t.readReg64 (.gpr 21) = slotAddress (view s) i := by
    have old : u.readReg64 (.gpr 21) = slotAddress (view s) i := by
      rw [phase.selection,known]
      rfl
    exact (keep 21 (by decide) (by decide)).trans (rfl.trans old)
  obtain ⟨tail,tested,next,tailEvents,tailBound⟩ := known_fit_test_bounded_recorded entry at36 selection value
  refine ⟨_,_,prepared.append (called.append tested),⟨next,sp,frame,
    saved_after_find entry phase.saved frame stable,
    (endpoint_after_find entry stable).trans phase.endpoint,
    endpoint_read_after_child entry stable phase.endpointRead,?_,?_,?_,?_⟩,⟨t,events,tail,rfl,done,tailEvents⟩,?_⟩
  · exact (keep 19 (by decide) (by decide)).trans (rfl.trans phase.enrPointer)
  · exact (keep 20 (by decide) (by decide)).trans (rfl.trans phase.recordPointer)
  · exact selection
  · exact Discv5.Model.NodeCount.ARM64.write_same _ 0 (slotAddress (view s) i) (sitePC s.pc 38) (by decide)

  · simp [knownFitsEvents,knownTrace]
    omega

/-- Projection retaining the bounded known-node admission interface. -/
theorem known_fit_route_bounded {s u : State} {i : Nat} (entry : Entry s enr) (children : CheckedChildren)
    (phase : RoutePhase s u enr) (known : findIndex s enr = some i)
    (fresh : ((view s).slots i).sequence.toNat < enr.seq.toNat) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ KnownFitsPhase s t i ∧ events.length ≤ 90277 := by
  obtain ⟨t,events,run,phase,_,bound⟩ := known_fit_route_bounded_recorded entry children phase known fresh
  exact ⟨t,events,run,phase,bound⟩

theorem known_fit_route {s u : State} {i : Nat} (entry : Entry s enr) (children : CheckedChildren)
    (phase : RoutePhase s u enr) (known : findIndex s enr = some i)
    (fresh : ((view s).slots i).sequence.toNat < enr.seq.toNat) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ KnownFitsPhase s t i := by
  obtain ⟨t,events,run,phase,_⟩ := known_fit_route_bounded entry children phase known fresh
  exact ⟨t,events,run,phase⟩

theorem retain_denied {s u : State} {i : Nat} (entry : Entry s enr) (phase : KnownFitsPhase s u i)
    (denied : knownPermitted s i = false) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ t.pc=continuation s ∧ t.status=.Running ∧
      t.readReg64 .x0=slotAddress (view s) i ∧ StackFrame s t.mem ∧ t.sp=s.sp ∧
      (∀ r : BitVec 5, 19≤r.toNat → r.toNat≤30 → t.readReg64 (.gpr r)=s.readReg64 (.gpr r)) := by
  have atReturn := phase.cursor
  change Cursor s (if knownPermitted s i then 83 else 104) u at atReturn
  simp only [denied,Bool.false_eq_true,if_false] at atReturn
  obtain ⟨t,tail,pc,sp,live,memory,result,abi,_,_⟩ :=
    finish entry (⟨atReturn.pc,atReturn.running,phase.saved,phase.sp⟩ : AfterCursor s 104 u)
  exact ⟨t,_,tail,pc,live,result.trans phase.result,memory.symm ▸ phase.frame,sp,abi⟩

end Discv5.NodeAdd.ARM64
