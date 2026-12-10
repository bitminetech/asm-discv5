import Proofs.Discv5NodeAddARM64FindResult

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in)

set_option maxHeartbeats 1600000

theorem endpoint_after_find {s u t : State} (entry : Entry s enr)
    (stable : ∀ a, ¬(Region.mk (stack s).base 96).Contains a → t.mem.cells a = u.mem.cells a) :
    Discv5.ENREndpoint.ARM64.readEndpoint t.mem (endpointBase s) =
      Discv5.ENREndpoint.ARM64.readEndpoint u.mem (endpointBase s) := by
  have word (i : Nat) (fit : i+8≤32) :
      t.mem.read64 (endpointBase s+BitVec.ofNat 64 i) =
        u.mem.read64 (endpointBase s+BitVec.ofNat 64 i) := by
    apply Discv5.ENREndpoint.ARM64.read64_same
    intro j hj
    apply stable
    intro hit
    apply child_frame_outside_endpoint entry hit
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact offset_in (endpoint_spill_valid entry) (show i+j<32 by omega)
  unfold Discv5.ENREndpoint.ARM64.readEndpoint
  rw [show endpointBase s = endpointBase s+BitVec.ofNat 64 0 by simp,
    word 0 (by decide)]
  simp only [BitVec.add_zero]
  rw [word 8 (by decide),word 16 (by decide),word 24 (by decide)]

theorem endpoint_read_after_child {s u t : State} (entry : Entry s enr)
    (stable : ∀ a, ¬(Region.mk (stack s).base 96).Contains a → t.mem.cells a = u.mem.cells a)
    (read : u.mem.canRead (endpointBase s) 32 = true) : t.mem.canRead (endpointBase s) 32 = true := by
  apply (Discv5.ENREndpoint.ARM64.canRead_same _ _ ?_).trans read
  intro j hj
  apply stable
  intro hit
  exact child_frame_outside_endpoint entry hit (offset_in (endpoint_spill_valid entry) hj)

structure RoutePhase (s t : State) (enr : EthLib.Networking.Enr.Enr) : Prop where
  cursor : Cursor s (if findIndex s enr = none then 40 else 27) t
  sp : t.sp = privateSP s
  frame : StackFrame s t.mem
  saved : SavedFrame s t.mem
  endpoint : Discv5.ENREndpoint.ARM64.readEndpoint t.mem (endpointBase s) =
    (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).2
  header : t.readReg64 (.gpr 28) = scratchBase s
  enrPointer : t.readReg64 (.gpr 19) = enrBase s
  recordPointer : t.readReg64 (.gpr 20) = recordBase s
  selection : t.readReg64 (.gpr 21) = ((findIndex s enr).map (slotAddress (view s))).getD 0
  endpointAvailable : (Discv5.ENREndpoint.reference
    (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 ≠ 0#64
  endpointRead : t.mem.canRead (endpointBase s) 32 = true
  lowerRead : ∀ j < 96, t.mem.canRead ((stack s).base+BitVec.ofNat 64 j) 1 = true
  result : t.readReg64 .x0 = ((findIndex s enr).map (slotAddress (view s))).getD 0

theorem route_bounded_recorded {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (phase : SelfPhase s u enr) (foreign : (view s).localId ≠
      Discv5.LogDistance.ARM64.readNodeId s.mem (enrBase s)) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ RoutePhase s t enr ∧
      (∃ middle childEvents, events =
        (([19,20,21,22,23,24].map (marked s)) ++ childEvents.map (Event.child .find)) ++
          ([25,26].map (marked s)) ∧
        Discv5.NodeFind.ARM64.Completed (findLinked s u) middle childEvents) ∧
      events.length ≤ 105666 := by
  obtain ⟨t,events,called,here,sp,frame,result,kept,stable,readable,bound,done⟩ := find_run_bounded_recorded entry children phase foreign
  obtain ⟨tested,next⟩ := find_test entry here
  change t.readReg64 .x0 = ((findIndex s enr).map (slotAddress (view s))).getD 0 at result
  have shift : (if t.readReg64 .x0 = 0#64 then (40 : Site) else 27) =
      (if findIndex s enr = none then 40 else 27) := by
    by_cases empty : findIndex s enr = none
    · have zero : t.readReg64 .x0 = 0#64 := result.trans ((find_none_iff entry).2 empty)
      simp only [if_pos empty,if_pos zero]
    · have nonzero : t.readReg64 .x0 ≠ 0#64 := fun zero => empty ((find_none_iff entry).1 (result.symm.trans zero))
      simp only [if_neg empty,if_neg nonzero]
  have hdr : (afterFindTest s t).readReg64 (.gpr 28) = t.readReg64 (.gpr 28) := rfl
  have ptr : (afterFindTest s t).readReg64 (.gpr 19) = t.readReg64 (.gpr 19) := rfl
  have raw : (afterFindTest s t).readReg64 (.gpr 20) = t.readReg64 (.gpr 20) := rfl
  refine ⟨_,_,called.append tested,⟨shift ▸ next,sp,frame,saved_after_find entry phase.saved frame stable,
    (endpoint_after_find entry stable).trans phase.endpoint,?_,?_,?_,?_,phase.endpointAvailable,endpoint_read_after_child entry stable phase.endpointRead,readable,?_⟩,⟨t,events,rfl,done⟩,?_⟩
  · exact hdr.trans ((kept 28 (by decide)).trans phase.header)
  · exact ptr.trans ((kept 19 (by decide)).trans phase.enrPointer)
  · exact raw.trans ((kept 20 (by decide)).trans phase.recordPointer)
  · exact (Discv5.Model.NodeCount.ARM64.write_same _ _ _ _ (by decide)).trans result
  · exact result
  · simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]
    omega

/-- Projection retaining the established bounded routing interface. -/
theorem route_bounded {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (phase : SelfPhase s u enr) (foreign : (view s).localId ≠
      Discv5.LogDistance.ARM64.readNodeId s.mem (enrBase s)) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ RoutePhase s t enr ∧ events.length ≤ 105666 := by
  obtain ⟨t,events,run,phase,_,bound⟩ := route_bounded_recorded entry children phase foreign
  exact ⟨t,events,run,phase,bound⟩

/-- Projection retaining the routing interface. -/
theorem route {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (phase : SelfPhase s u enr) (foreign : (view s).localId ≠
      Discv5.LogDistance.ARM64.readNodeId s.mem (enrBase s)) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ RoutePhase s t enr := by
  obtain ⟨t,events,run,phase,_⟩ := route_bounded entry children phase foreign
  exact ⟨t,events,run,phase⟩

end Discv5.NodeAdd.ARM64
