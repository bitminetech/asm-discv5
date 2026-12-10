import Proofs.Discv5NodeAddARM64Count

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt)
open Discv5.Model.Closer.ARM64 (compareFlags compare_carry)
open Discv5.Reference.NodeCount (resultAddress)

set_option maxHeartbeats 2300000
set_option maxRecDepth 9000

def countLinked (s u : State) (enr : EthLib.Networking.Enr.Enr) (start : Nat) (tag : BitVec 16) : State :=
  let a := writeAt u 0 (scratchBase s) (sitePC s.pc (Fin.ofNat 111 (start+1)))
  let b := writeAt a 1 (selectedBucket s enr) (sitePC s.pc (Fin.ofNat 111 (start+2)))
  let c := writeAt b 2 (tag.zeroExtend 64) (sitePC s.pc (Fin.ofNat 111 (start+3)))
  linked s c (Fin.ofNat 111 (start+3)) (childPC s.pc .count)

theorem count_setup {s u : State} {start a b call next : Site} (entry : Entry s enr)
    (cursor : Cursor s start u) (frame : StackFrame s u.mem) (sp : u.sp=privateSP s)
    (header : u.readReg64 (.gpr 28)=scratchBase s) (bucket : u.readReg64 (.gpr 22)=selectedBucket s enr)
    (kind : BitVec 16) (delta : Address)
    (opcode0 : instructions[start.val]! = .logicalShift .W64 .ORR .x0 .xzr (.gpr 28) .LSL 0)
    (opcode1 : instructions[a.val]! = .logicalShift .W64 .ORR .x1 .xzr (.gpr 22) .LSL 0)
    (opcode2 : instructions[b.val]! = .moveWide .W64 .MOVZ .x2 kind 0)
    (branch : instructions[call.val]! = .bl delta)
    (edges : BitVec.ofNat 64 (4*start.val)+4#64=BitVec.ofNat 64 (4*a.val) ∧
      BitVec.ofNat 64 (4*a.val)+4#64=BitVec.ofNat 64 (4*b.val) ∧
      BitVec.ofNat 64 (4*b.val)+4#64=BitVec.ofNat 64 (4*call.val) ∧
      BitVec.ofNat 64 (4*call.val)+4#64=BitVec.ofNat 64 (4*next.val))
    (target : sitePC s.pc call+delta=childPC s.pc .count) :
    let step0 := writeAt u 0 (scratchBase s) (sitePC s.pc a)
    let step1 := writeAt step0 1 (selectedBucket s enr) (sitePC s.pc b)
    let step2 := writeAt step1 2 (kind.zeroExtend 64) (sitePC s.pc call)
    let v := linked s step2 call (childPC s.pc .count)
    Replay s.pc (continuation s) u ([start,a,b,call].map (marked s)) v ∧ CountSetup s v next := by
  obtain ⟨first,there⟩ := cursor.move (j:=a) entry 0 28 (by decide) opcode0 edges.1
  rw [header] at first there
  let step0 := writeAt u 0 (scratchBase s) (sitePC s.pc a)
  have cursor : Cursor s a step0 := there
  obtain ⟨second,there⟩ := cursor.move (j:=b) entry 1 22 (by decide) opcode1 edges.2.1
  have select : step0.readReg64 (.gpr 22)=selectedBucket s enr := rfl.trans bucket
  rw [select] at second there
  obtain ⟨third,fourth⟩ := there.literal (j:=call) entry 2 kind (by decide) opcode2 edges.2.2.1
  exact ⟨first.append (second.append (third.append (fourth.link entry delta _ branch target))),
    ⟨rfl,site_edge _ _ _ 4#64 edges.2.2.2,rfl,sp,there.running,frame⟩⟩

theorem count_bounded (s : State) (bucket kind : Address) :
    (countView s bucket kind).count≤442 := by
  have h := Discv5.Reference.NodeCount.prefix_count (fun i => ((view s).slots i).countView)
    bucket kind 442
  change (countView s bucket kind).count = _ at h
  rw [h]
  exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range]; exact Nat.le_refl _)

theorem expected_count_nat (s : State) (bucket kind : Address) :
    (expectedCount s bucket kind).1.toNat = (countView s bucket kind).count := by
  change (BitVec.ofNat 64 (countView s bucket kind).count).toNat = _
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  have := count_bounded s bucket kind
  omega

structure CountPhase (s u : State) (site : Site) (bucket kind : Address) : Prop where
  cursor : Cursor s site u
  sp : u.sp=privateSP s
  frame : StackFrame s u.mem
  saved : SavedFrame s u.mem
  endpoint : Discv5.ENREndpoint.ARM64.readEndpoint u.mem (endpointBase s) = expectedEndpoint s
  endpointRead : u.mem.canRead (endpointBase s) 32 = true
  header : u.readReg64 (.gpr 28) = scratchBase s
  remote : u.readReg64 (.gpr 19) = enrBase s
  record : u.readReg64 (.gpr 20) = recordBase s
  bucketReg : u.readReg64 (.gpr 22) = bucket
  count : u.readReg64 .x0 = (expectedCount s bucket kind).1
  free : u.readReg64 .x1 = (expectedCount s bucket kind).2.1
  oldest : u.readReg64 .x2 = (expectedCount s bucket kind).2.2

theorem count_phase_bounded_recorded {s u v : State} {call next : Site} (entry : Entry s enr) (children : CheckedChildren)
    (saved : SavedFrame s u.mem)
    (endpoint : Discv5.ENREndpoint.ARM64.readEndpoint u.mem (endpointBase s) = expectedEndpoint s)
    (readable : u.mem.canRead (endpointBase s) 32 = true)
    (header : v.readReg64 (.gpr 28) = scratchBase s)
    (remote : v.readReg64 (.gpr 19) = enrBase s)
    (record : v.readReg64 (.gpr 20) = recordBase s)
    (bucket : v.readReg64 (.gpr 22) = v.readReg64 .x1)
    (memory : v.mem=u.mem)
    (bound : childAt call = some .count)
    (edge : BitVec.ofNat 64 (4*call.val)+4#64=BitVec.ofNat 64 (4*next.val))
    (setup : CountSetup s v next) :
    ∃ (t : State) (events : List (Observation .count)),
      Replay s.pc (continuation s) v (events.map (Event.child .count)) t ∧
      CountPhase s t next (v.readReg64 .x1) (v.readReg64 .x2) ∧ events.length ≤ 7523 ∧
      Discv5.Requirements.NodeCount.ARM64.Completed v t events := by
  obtain ⟨t,events,ran,cursor,sp,mem,returned,kept,limit,done⟩ := count_run_bounded_recorded entry children bound edge setup
  have same := mem.trans memory
  refine ⟨t,events,ran,⟨cursor,sp.trans setup.sp,mem.symm ▸ setup.frame,same.symm ▸ saved,
    same.symm ▸ endpoint,same.symm ▸ readable,?_,?_,?_,?_,?_,?_,?_⟩,limit,done⟩
  · exact (kept 28 (by unfold Discv5.Model.NodeCount.ARM64.clobbered; decide)).trans header
  · exact (kept 19 (by unfold Discv5.Model.NodeCount.ARM64.clobbered; decide)).trans remote
  · exact (kept 20 (by unfold Discv5.Model.NodeCount.ARM64.clobbered; decide)).trans record
  · exact (kept 22 (by unfold Discv5.Model.NodeCount.ARM64.clobbered; decide)).trans bucket
  · exact congrArg Prod.fst returned
  · exact congrArg (fun r => r.2.1) returned
  · exact congrArg (fun r => r.2.2) returned

/-- Projection retaining the bounded count-phase interface. -/
theorem count_phase_bounded {s u v : State} {call next : Site} (entry : Entry s enr) (children : CheckedChildren)
    (saved : SavedFrame s u.mem)
    (endpoint : Discv5.ENREndpoint.ARM64.readEndpoint u.mem (endpointBase s) = expectedEndpoint s)
    (readable : u.mem.canRead (endpointBase s) 32 = true)
    (header : v.readReg64 (.gpr 28) = scratchBase s)
    (remote : v.readReg64 (.gpr 19) = enrBase s)
    (record : v.readReg64 (.gpr 20) = recordBase s)
    (bucket : v.readReg64 (.gpr 22) = v.readReg64 .x1)
    (memory : v.mem=u.mem)
    (bound : childAt call = some .count)
    (edge : BitVec.ofNat 64 (4*call.val)+4#64=BitVec.ofNat 64 (4*next.val))
    (setup : CountSetup s v next) :
    ∃ (t : State) (events : List (Observation .count)),
      Replay s.pc (continuation s) v (events.map (Event.child .count)) t ∧
      CountPhase s t next (v.readReg64 .x1) (v.readReg64 .x2) ∧ events.length ≤ 7523 := by
  obtain ⟨t,events,run,phase,limit,_⟩ :=
    count_phase_bounded_recorded entry children saved endpoint readable header remote record bucket memory bound edge setup
  exact ⟨t,events,run,phase,limit⟩

theorem count_phase {s u v : State} {call next : Site} (entry : Entry s enr) (children : CheckedChildren)
    (saved : SavedFrame s u.mem)
    (endpoint : Discv5.ENREndpoint.ARM64.readEndpoint u.mem (endpointBase s) = expectedEndpoint s)
    (readable : u.mem.canRead (endpointBase s) 32 = true)
    (header : v.readReg64 (.gpr 28) = scratchBase s)
    (remote : v.readReg64 (.gpr 19) = enrBase s)
    (record : v.readReg64 (.gpr 20) = recordBase s)
    (bucket : v.readReg64 (.gpr 22) = v.readReg64 .x1)
    (memory : v.mem=u.mem)
    (bound : childAt call = some .count)
    (edge : BitVec.ofNat 64 (4*call.val)+4#64=BitVec.ofNat 64 (4*next.val))
    (setup : CountSetup s v next) :
    ∃ (t : State) (events : List (Observation .count)),
      Replay s.pc (continuation s) v (events.map (Event.child .count)) t ∧
      CountPhase s t next (v.readReg64 .x1) (v.readReg64 .x2) := by
  obtain ⟨t,events,run,phase,_⟩ := count_phase_bounded entry children saved endpoint readable header remote record bucket memory bound edge setup
  exact ⟨t,events,run,phase⟩

theorem count_members_bounded_recorded {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (phase : NewFitsPhase s u enr)
    (allowed : fits (view s) (expectedEndpoint s) (selectedBucket s enr) 0 = true) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CountPhase s t 54 (selectedBucket s enr) 1 ∧
      (∃ childEvents, events = [50,51,52,53].map (marked s) ++ childEvents.map (Event.child .count) ∧
        CountSetup s (countLinked s u enr 50 1) 54 ∧
        Discv5.Requirements.NodeCount.ARM64.Completed (countLinked s u enr 50 1) t childEvents) ∧ events.length ≤ 7527 := by
  have cursor := phase.cursor
  rw [if_pos allowed] at cursor
  have target := (call_destination s.pc (i:=53) (callee:=.count) (delta:=-948#64) (by decide)).2.2
  obtain ⟨prepare,setup⟩ := count_setup (start:=50) (a:=51) (b:=52) (call:=53) (next:=54)
    entry cursor phase.frame phase.sp phase.header phase.bucket 1 (-948#64)
    rfl rfl rfl rfl (by decide) target
  let v := countLinked s u enr 50 1
  have ready : CountSetup s v 54 := setup
  have header : v.readReg64 (.gpr 28) = scratchBase s := rfl.trans phase.header
  have remote : v.readReg64 (.gpr 19) = enrBase s := rfl.trans phase.remote
  have record : v.readReg64 (.gpr 20) = recordBase s := rfl.trans phase.record
  have bucket : v.readReg64 (.gpr 22) = v.readReg64 .x1 := phase.bucket
  obtain ⟨t,events,ran,after,limit,done⟩ := count_phase_bounded_recorded (call:=53) entry children phase.saved
    phase.endpoint phase.endpointRead header remote record bucket rfl rfl (by decide) ready
  refine ⟨t,_,prepare.append ran,after,⟨events,rfl,ready,done⟩,?_⟩
  simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]
  omega

/-- Projection retaining the bounded first count interface. -/
theorem count_members_bounded {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (phase : NewFitsPhase s u enr)
    (allowed : fits (view s) (expectedEndpoint s) (selectedBucket s enr) 0 = true) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CountPhase s t 54 (selectedBucket s enr) 1 ∧ events.length ≤ 7527 := by
  obtain ⟨t,events,run,phase,_,bound⟩ := count_members_bounded_recorded entry children phase allowed
  exact ⟨t,events,run,phase,bound⟩

theorem count_members {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (phase : NewFitsPhase s u enr)
    (allowed : fits (view s) (expectedEndpoint s) (selectedBucket s enr) 0 = true) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CountPhase s t 54 (selectedBucket s enr) 1 := by
  obtain ⟨t,events,run,phase,_⟩ := count_members_bounded entry children phase allowed
  exact ⟨t,events,run,phase⟩

end Discv5.NodeAdd.ARM64
