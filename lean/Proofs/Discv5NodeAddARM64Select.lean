import Proofs.Discv5NodeAddARM64CountPrepare

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same)
open Discv5.Model.Closer.ARM64 (compareFlags compare_carry)
open Discv5.Reference.NodeCount (resultAddress)

set_option maxHeartbeats 2300000
set_option maxRecDepth 9000

def afterMembersCmp (s u : State) : State :=
  let a := writeAt u 21 (u.readReg64 .x1) (sitePC s.pc 55)
  (a.setPState (compareFlags (u.readReg64 .x0) 16#64)).setPC (sitePC s.pc 56)

theorem count_members_test {s u : State} {bucket : Address} (entry : Entry s enr)
    (phase : CountPhase s u 54 bucket 1) :
    Replay s.pc (continuation s) u ([54,55].map (marked s)) (afterMembersCmp s u) ∧
      Cursor s 56 (afterMembersCmp s u) := by
  obtain ⟨moved,at55⟩ := phase.cursor.move (j:=55) entry 21 1 (by decide) rfl (by decide)
  let a := writeAt u 21 (u.readReg64 .x1) (sitePC s.pc 55)
  have next : Cursor s 55 a := at55
  obtain ⟨tested,at56⟩ := next.compareImm (j:=56) entry 0 16 rfl (by decide)
  exact ⟨moved.append tested,at56⟩

def chosenKind (s : State) (bucket : Address) : BitVec 8 :=
  if (countView s bucket 1).count<16 then 1 else 2

def chosenSlot (s : State) (bucket : Address) : Option Nat :=
  if (countView s bucket 1).count<16 then (countView s bucket 1).free
  else
    let r := countView s bucket 2
    if r.count<10 then r.free else r.oldest

structure Selected (s t : State) (bucket : Address) : Prop where
  cursor : Cursor s 68 t
  sp : t.sp=privateSP s
  frame : StackFrame s t.mem
  saved : SavedFrame s t.mem
  endpoint : Discv5.ENREndpoint.ARM64.readEndpoint t.mem (endpointBase s) = expectedEndpoint s
  endpointRead : t.mem.canRead (endpointBase s) 32 = true
  header : t.readReg64 (.gpr 28) = scratchBase s
  remote : t.readReg64 (.gpr 19) = enrBase s
  record : t.readReg64 (.gpr 20) = recordBase s
  bucketReg : t.readReg64 (.gpr 22) = bucket
  marker : t.readReg64 (.gpr 23) = (chosenKind s bucket).zeroExtend 64
  selection : t.readReg64 (.gpr 21) = resultAddress (tableBase s) (chosenSlot s bucket)

theorem member_free_bounded_recorded {s u : State} {bucket : Address} (entry : Entry s enr)
    (phase : CountPhase s u 54 bucket 1) (openSlot : (countView s bucket 1).count<16) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ Selected s t bucket ∧
      (∃ sites : List Site, events = sites.map (marked s)) ∧ events.length ≤ 5 := by
  obtain ⟨tested,at56⟩ := count_members_test entry phase
  have carry : ConditionHolds .CS (afterMembersCmp s u).pstate = false := by
    change (compareFlags (u.readReg64 .x0) 16#64).c = false
    rw [compare_carry,phase.count,expected_count_nat]
    exact decide_eq_false (by change ¬16≤(countView s bucket 1).count; omega)
  obtain ⟨guard,at57⟩ := at56.conditional (j:=57) entry .CS 12#64 false rfl carry (by decide)
  obtain ⟨marker,at58⟩ := at57.literalByte (j:=58) entry 23 1 (by decide) rfl (by decide)
  obtain ⟨jump,at68⟩ := at58.jump (j:=68) entry 40#64 rfl (by decide)
  refine ⟨_,_,tested.append (guard.append (marker.append jump)),⟨at68,phase.sp,phase.frame,
    phase.saved,phase.endpoint,phase.endpointRead,?_,?_,?_,?_,?_,?_⟩,⟨[54,55,56,57,58],rfl⟩,?_⟩
  · exact phase.header
  · exact phase.remote
  · exact phase.record
  · exact phase.bucketReg
  · rw [chosenKind,if_pos openSlot]
    exact write_same _ 23 _ (sitePC s.pc 58) (by decide)
  · rw [chosenSlot,if_pos openSlot]
    exact (write_same u 21 (u.readReg64 .x1) (sitePC s.pc 55) (by decide)).trans phase.free

  · simp

theorem member_free_bounded {s u : State} {bucket : Address} (entry : Entry s enr)
    (phase : CountPhase s u 54 bucket 1) (openSlot : (countView s bucket 1).count<16) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ Selected s t bucket ∧ events.length ≤ 5 := by
  obtain ⟨t,events,run,phase,_,bound⟩ := member_free_bounded_recorded entry phase openSlot
  exact ⟨t,events,run,phase,bound⟩

theorem member_free {s u : State} {bucket : Address} (entry : Entry s enr)
    (phase : CountPhase s u 54 bucket 1) (openSlot : (countView s bucket 1).count<16) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ Selected s t bucket := by
  obtain ⟨t,events,run,phase,_⟩ := member_free_bounded entry phase openSlot
  exact ⟨t,events,run,phase⟩

theorem count_replacements_bounded_recorded {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (phase : CountPhase s u 54 (selectedBucket s enr) 1)
    (saturated : 16≤(countView s (selectedBucket s enr) 1).count) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CountPhase s t 63 (selectedBucket s enr) 2 ∧
      (∃ childEvents, events = [54,55,56,59,60,61,62].map (marked s) ++ childEvents.map (Event.child .count) ∧
        CountSetup s (countLinked s ((afterMembersCmp s u).setPC (sitePC s.pc 59)) enr 59 2) 63 ∧
        Discv5.Requirements.NodeCount.ARM64.Completed
          (countLinked s ((afterMembersCmp s u).setPC (sitePC s.pc 59)) enr 59 2) t childEvents) ∧ events.length ≤ 7530 := by
  obtain ⟨tested,at56⟩ := count_members_test entry phase
  have carry : ConditionHolds .CS (afterMembersCmp s u).pstate = true := by
    change (compareFlags (u.readReg64 .x0) 16#64).c = true
    rw [compare_carry,phase.count,expected_count_nat]
    exact decide_eq_true saturated
  obtain ⟨guard,at59⟩ := at56.conditional (j:=59) entry .CS 12#64 true rfl carry (by decide)
  let a := (afterMembersCmp s u).setPC (sitePC s.pc 59)
  have cursor : Cursor s 59 a := at59
  have target := (call_destination s.pc (i:=62) (callee:=.count) (delta:=-984#64) (by decide)).2.2
  obtain ⟨prepare,setup⟩ := count_setup (start:=59) (a:=60) (b:=61) (call:=62) (next:=63)
    entry cursor (show StackFrame s a.mem from phase.frame) (show a.sp=privateSP s from phase.sp)
    (show a.readReg64 (.gpr 28)=scratchBase s from phase.header)
    (show a.readReg64 (.gpr 22)=selectedBucket s enr from phase.bucketReg)
    2 (-984#64) rfl rfl rfl rfl (by decide) target
  let v := countLinked s a enr 59 2
  have ready : CountSetup s v 63 := setup
  have header : v.readReg64 (.gpr 28) = scratchBase s := phase.header
  have remote : v.readReg64 (.gpr 19) = enrBase s := phase.remote
  have record : v.readReg64 (.gpr 20) = recordBase s := phase.record
  have bucket : v.readReg64 (.gpr 22) = v.readReg64 .x1 := phase.bucketReg
  obtain ⟨t,events,ran,after,limit,done⟩ := count_phase_bounded_recorded (call:=62) entry children phase.saved
    phase.endpoint phase.endpointRead header remote record bucket rfl rfl (by decide) ready
  refine ⟨t,_,tested.append (guard.append (prepare.append ran)),after,⟨events,rfl,ready,done⟩,?_⟩
  simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]
  omega

theorem count_replacements_bounded {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (phase : CountPhase s u 54 (selectedBucket s enr) 1)
    (saturated : 16≤(countView s (selectedBucket s enr) 1).count) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CountPhase s t 63 (selectedBucket s enr) 2 ∧ events.length ≤ 7530 := by
  obtain ⟨t,events,run,phase,_,bound⟩ := count_replacements_bounded_recorded entry children phase saturated
  exact ⟨t,events,run,phase,bound⟩

theorem count_replacements {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (phase : CountPhase s u 54 (selectedBucket s enr) 1)
    (saturated : 16≤(countView s (selectedBucket s enr) 1).count) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CountPhase s t 63 (selectedBucket s enr) 2 := by
  obtain ⟨t,events,run,phase,_⟩ := count_replacements_bounded entry children phase saturated
  exact ⟨t,events,run,phase⟩

def afterReplacementCmp (s u : State) : State :=
  let a := writeAt u 21 (u.readReg64 .x1) (sitePC s.pc 64)
  (a.setPState (compareFlags (u.readReg64 .x0) 10#64)).setPC (sitePC s.pc 65)

theorem select_replacement_bounded_recorded {s u : State} {bucket : Address} (entry : Entry s enr)
    (phase : CountPhase s u 63 bucket 2) (saturated : 16≤(countView s bucket 1).count) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ Selected s t bucket ∧
      (∃ sites : List Site, events = sites.map (marked s)) ∧ events.length ≤ 5 := by
  obtain ⟨moved,at64⟩ := phase.cursor.move (j:=64) entry 21 1 (by decide) rfl (by decide)
  let a := writeAt u 21 (u.readReg64 .x1) (sitePC s.pc 64)
  have next : Cursor s 64 a := at64
  obtain ⟨tested,at65⟩ := next.compareImm (j:=65) entry 0 10 rfl (by decide)
  have guardAt : Cursor s 65 (afterReplacementCmp s u) := at65
  have flags : ConditionHolds .CC (afterReplacementCmp s u).pstate = !decide (10≤(countView s bucket 2).count) := by
    change (!(compareFlags (u.readReg64 .x0) 10#64).c) = _
    rw [compare_carry,phase.count,expected_count_nat]
    rfl
  have kind : chosenKind s bucket = 2 := if_neg (by omega)
  by_cases free : (countView s bucket 2).count<10
  · have branch : ConditionHolds .CC (afterReplacementCmp s u).pstate = true := by
      rw [flags,decide_eq_false (by omega : ¬10≤(countView s bucket 2).count)]
      rfl
    obtain ⟨guard,at67⟩ := guardAt.conditional (j:=67) entry .CC 8#64 true rfl branch (by decide)
    obtain ⟨markedEnd,at68⟩ := at67.literalByte (j:=68) entry 23 2 (by decide) rfl (by decide)
    refine ⟨_,_,moved.append (tested.append (guard.append markedEnd)),⟨at68,phase.sp,phase.frame,
      phase.saved,phase.endpoint,phase.endpointRead,phase.header,phase.remote,phase.record,
      phase.bucketReg,?_,?_⟩,⟨[63,64,65,67],rfl⟩,?_⟩
    · rw [kind]
      exact write_same _ 23 _ (sitePC s.pc 68) (by decide)
    · unfold chosenSlot
      rw [if_neg (by omega : ¬(countView s bucket 1).count<16),if_pos free]
      exact (write_same u 21 (u.readReg64 .x1) (sitePC s.pc 64) (by decide)).trans phase.free
    · simp
  · have branch : ConditionHolds .CC (afterReplacementCmp s u).pstate = false := by
      rw [flags,decide_eq_true (by omega : 10≤(countView s bucket 2).count)]
      rfl
    obtain ⟨guard,at66⟩ := guardAt.conditional (j:=66) entry .CC 8#64 false rfl branch (by decide)
    obtain ⟨oldest,at67⟩ := at66.move (j:=67) entry 21 2 (by decide) rfl (by decide)
    obtain ⟨markedEnd,at68⟩ := at67.literalByte (j:=68) entry 23 2 (by decide) rfl (by decide)
    refine ⟨_,_,moved.append (tested.append (guard.append (oldest.append markedEnd))),⟨at68,phase.sp,phase.frame,
      phase.saved,phase.endpoint,phase.endpointRead,phase.header,phase.remote,phase.record,
      phase.bucketReg,?_,?_⟩,⟨[63,64,65,66,67],rfl⟩,?_⟩
    · rw [kind]
      exact write_same _ 23 _ (sitePC s.pc 68) (by decide)
    · unfold chosenSlot
      rw [if_neg (by omega : ¬(countView s bucket 1).count<16),if_neg free]
      exact (write_same ((afterReplacementCmp s u).setPC (sitePC s.pc 66)) 21
        (u.readReg64 .x2) (sitePC s.pc 67) (by decide)).trans phase.oldest
    · simp

theorem select_replacement_bounded {s u : State} {bucket : Address} (entry : Entry s enr)
    (phase : CountPhase s u 63 bucket 2) (saturated : 16≤(countView s bucket 1).count) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ Selected s t bucket ∧ events.length ≤ 5 := by
  obtain ⟨t,events,run,phase,_,bound⟩ := select_replacement_bounded_recorded entry phase saturated
  exact ⟨t,events,run,phase,bound⟩

theorem select_replacement {s u : State} {bucket : Address} (entry : Entry s enr)
    (phase : CountPhase s u 63 bucket 2) (saturated : 16≤(countView s bucket 1).count) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ Selected s t bucket := by
  obtain ⟨t,events,run,phase,_⟩ := select_replacement_bounded entry phase saturated
  exact ⟨t,events,run,phase⟩

/-- Exact marked-wrapper and checked count-call segments used by selection. -/
inductive SelectionEvents (s : State) : List Event → Prop where
  | marked (sites : List Site) : SelectionEvents s (sites.map (marked s))
  | count {v t : State} {next : Site} {trace : List (Observation .count)}
      (setup : CountSetup s v next)
      (done : Discv5.Requirements.NodeCount.ARM64.Completed v t trace) :
      SelectionEvents s (trace.map (Event.child .count))
  | append {left right : List Event} : SelectionEvents s left → SelectionEvents s right →
      SelectionEvents s (left ++ right)

theorem selected_slot_bounded_recorded {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (phase : NewFitsPhase s u enr)
    (allowed : fits (view s) (expectedEndpoint s) (selectedBucket s enr) 0 = true) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ Selected s t (selectedBucket s enr) ∧
      SelectionEvents s events ∧ events.length ≤ 15062 := by
  obtain ⟨t,head,ran,count,⟨trace,headEq,ready,done⟩,headBound⟩ := count_members_bounded_recorded entry children phase allowed
  have headLoan : SelectionEvents s head := by
    rw [headEq]
    exact .append (.marked _) (.count ready done)
  by_cases free : (countView s (selectedBucket s enr) 1).count<16
  · obtain ⟨endState,tail,finish,chosen,⟨sites,tailEq⟩,tailBound⟩ := member_free_bounded_recorded entry count free
    have tailLoan : SelectionEvents s tail := tailEq.symm ▸ .marked sites
    refine ⟨endState,_,ran.append finish,chosen,.append headLoan tailLoan,?_⟩
    simp only [List.length_append]
    omega
  · obtain ⟨v,extra,continued,replacement,⟨trace,extraEq,ready,done⟩,extraBound⟩ := count_replacements_bounded_recorded entry children count (by omega)
    have extraLoan : SelectionEvents s extra := by
      rw [extraEq]
      exact .append (.marked _) (.count ready done)
    obtain ⟨endState,tail,finish,chosen,⟨sites,tailEq⟩,tailBound⟩ := select_replacement_bounded_recorded entry replacement (by omega)
    have tailLoan : SelectionEvents s tail := tailEq.symm ▸ .marked sites
    refine ⟨endState,_,ran.append (continued.append finish),chosen,.append headLoan (.append extraLoan tailLoan),?_⟩
    simp only [List.length_append]
    omega

/-- Projection retaining the bounded selection interface. -/
theorem selected_slot_bounded {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (phase : NewFitsPhase s u enr)
    (allowed : fits (view s) (expectedEndpoint s) (selectedBucket s enr) 0 = true) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ Selected s t (selectedBucket s enr) ∧ events.length ≤ 15062 := by
  obtain ⟨t,events,run,phase,_,bound⟩ := selected_slot_bounded_recorded entry children phase allowed
  exact ⟨t,events,run,phase,bound⟩

theorem selected_slot {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (phase : NewFitsPhase s u enr)
    (allowed : fits (view s) (expectedEndpoint s) (selectedBucket s enr) 0 = true) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ Selected s t (selectedBucket s enr) := by
  obtain ⟨t,events,run,phase,_⟩ := selected_slot_bounded entry children phase allowed
  exact ⟨t,events,run,phase⟩

end Discv5.NodeAdd.ARM64
