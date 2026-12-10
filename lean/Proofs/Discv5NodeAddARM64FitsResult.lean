import Proofs.Discv5NodeAddARM64FitsEntry

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

theorem fits_candidate {s v : State} {site : Site} (setup : FitsSetup s v enr site) :
    Discv5.IPFits.ARM64.endpoint v.mem (Discv5.IPFits.ARM64.candidateBase v) =
      subnetEndpoint (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).2 := by
  rw [show Discv5.IPFits.ARM64.candidateBase v = endpointBase s from setup.candidate]
  exact congrArg subnetEndpoint setup.endpoint

theorem StackFrame.nodeByte {s : State} {m : Memory} (frame : StackFrame s m) (entry : Entry s enr)
    {i off : Nat} (fit : i<442) (within : off<448) :
    m.read8 (slotAddress (view s) i+BitVec.ofNat 64 off) =
      s.mem.read8 (slotAddress (view s) i+BitVec.ofNat 64 off) := by
  unfold Memory.read8
  rw [frame.regionCells entry (r:=tableLoan s) (by simp [readRegions]) (table_not_stack s)
    (table_byte entry fit within)]

theorem StackFrame.nodeWord {s : State} {m : Memory} (frame : StackFrame s m) (entry : Entry s enr)
    {i off : Nat} (fit : i<442) (within : off+8≤448) :
    m.read64 (slotAddress (view s) i+BitVec.ofNat 64 off) =
      s.mem.read64 (slotAddress (view s) i+BitVec.ofNat 64 off) := by
  have h := frame.loanWord entry (r:=tableLoan s) (by simp [readRegions]) (table_not_stack s)
    (448*i+off) (table_piece_fits fit within)
  change m.read64 (nodePiece s i off 8).base = s.mem.read64 (nodePiece s i off 8).base at h
  rwa [node_piece_base] at h

theorem fits_slot {s v : State} {site : Site} (entry : Entry s enr) (setup : FitsSetup s v enr site)
    {i : Nat} (fit : i<442) :
    Discv5.IPFits.ARM64.slot v i =
      ⟨slotAddress (view s) i,((view s).slots i).marker != 0,((view s).slots i).bucket,
        subnetEndpoint ((view s).slots i).endpoint⟩ := by
  have base : Discv5.IPFits.ARM64.slotBase v i = slotAddress (view s) i := by
    unfold Discv5.IPFits.ARM64.slotBase Discv5.IPFits.ARM64.tableBase
    rw [fits_stateBase entry setup]
    change tableBase s+BitVec.ofNat 64 (i*448)=tableBase s+BitVec.ofNat 64 (448*i)
    rw [Nat.mul_comm i 448]
  let a := slotAddress (view s) i
  have left :
      Discv5.IPFits.ARM64.slot v i =
        ⟨a, v.mem.read8 (a+BitVec.ofNat 64 104) != 0, v.mem.read8 (a+BitVec.ofNat 64 105),
          ⟨v.mem.read64 (a+BitVec.ofNat 64 80),
            ⟨v.mem.read64 (a+BitVec.ofNat 64 88),v.mem.read64 (a+BitVec.ofNat 64 96)⟩⟩⟩ := by
    unfold Discv5.IPFits.ARM64.slot
    rw [base]
    unfold Discv5.IPFits.ARM64.endpoint Discv5.IPLAN.ARM64.addressBytes
    dsimp only
    rw [BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have right :
      (⟨slotAddress (view s) i,((view s).slots i).marker != 0,((view s).slots i).bucket,
        subnetEndpoint ((view s).slots i).endpoint⟩ : Discv5.IPFits.Slot) =
        ⟨a, s.mem.read8 (a+BitVec.ofNat 64 104) != 0, s.mem.read8 (a+BitVec.ofNat 64 105),
          ⟨s.mem.read64 (a+BitVec.ofNat 64 80),
            ⟨s.mem.read64 (a+BitVec.ofNat 64 88),s.mem.read64 (a+BitVec.ofNat 64 96)⟩⟩⟩ := by
    change (⟨a,s.mem.read8 (a+104#64) != 0,s.mem.read8 (a+105#64),
      ⟨s.mem.read64 (a+72#64+8#64),⟨s.mem.read64 (a+72#64+16#64),s.mem.read64 (a+72#64+24#64)⟩⟩⟩ :
      Discv5.IPFits.Slot) = _
    rw [BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  rw [left,right,setup.frame.nodeByte entry fit (off:=104) (by decide),
    setup.frame.nodeByte entry fit (off:=105) (by decide),
    setup.frame.nodeWord entry fit (off:=80) (by decide),
    setup.frame.nodeWord entry fit (off:=88) (by decide),
    setup.frame.nodeWord entry fit (off:=96) (by decide)]

theorem fits_slots {s v : State} {site : Site} (entry : Entry s enr) (setup : FitsSetup s v enr site) :
    (List.ofFn (fun i : Fin Discv5.IPFits.ARM64.slots => Discv5.IPFits.ARM64.slot v i.val)) =
      ipSlots (view s) := by
  apply List.ext_getElem
  · unfold ipSlots
    rw [List.length_ofFn,List.length_map,List.length_range]
    rfl
  · intro i left right
    rw [List.getElem_ofFn]
    have valid : i<442 := by
      change i < (List.map _ (List.range Discv5.Reference.NodeCount.slots)).length at right
      rw [List.length_map,List.length_range] at right
      exact right
    unfold ipSlots
    simp only [List.getElem_map,List.getElem_range]
    exact fits_slot entry setup valid

theorem fits_result {s v : State} {site : Site} (entry : Entry s enr) (setup : FitsSetup s v enr site) :
    (Discv5.IPFits.ARM64.result v != 0#64) =
      fits (view s) (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).2
        (v.readReg64 .x2) (v.readReg64 .x3) := by
  unfold Discv5.IPFits.ARM64.result fits
  rw [fits_policy entry setup,fits_candidate setup,fits_slots entry setup]
  rfl

theorem fits_run_bounded_recorded {s v : State} {call next : Site} (entry : Entry s enr) (children : CheckedChildren)
    (bound : childAt call = some .fits) (edge : BitVec.ofNat 64 (4*call.val)+4#64 = BitVec.ofNat 64 (4*next.val))
    (setup : FitsSetup s v enr next) :
    ∃ (t : State) (events : List (Observation .fits)),
      Replay s.pc (continuation s) v (events.map (Event.child .fits)) t ∧
      Cursor s next t ∧ t.sp = privateSP s ∧ StackFrame s t.mem ∧
      ((t.readReg64 .x0 != 0#64) =
        fits (view s) (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).2
          (v.readReg64 .x2) (v.readReg64 .x3)) ∧
      Discv5.IPFits.ARM64.Nonvolatile v t ∧
      (∀ a, ¬(Region.mk (stack s).base 96).Contains a → t.mem.cells a = v.mem.cells a) ∧ events.length ≤ 90264 ∧
      Discv5.IPFits.ARM64.Completed v t events := by
  have ready := fits_entry entry setup
  have link := setup.link.trans (site_edge s.pc _ _ 4#64 edge).symm
  obtain ⟨t,events,done,limit,_,_⟩ := children.fits.termination v ready
  have replay : Replay s.pc (continuation s) v (events.map (Event.child .fits)) t := by
    simpa only [List.append_nil] using
      (Replay.child (base:=s.pc) (stop:=continuation s) call bound setup.pc link ready done (.done t))
  change events.length ≤ 90264 at limit
  have value := children.fits.reference v t events ready done
  have abi := children.fits.abi v t events ready done
  have safety := (children.fits.memorySafety v t events ready done).2
  have stackEq : Discv5.IPFits.ARM64.stack v = ⟨(stack s).base,96⟩ := by
    unfold Discv5.IPFits.ARM64.stack
    rw [child_stack_base setup.sp]
  have stable (a : Address) (outside : ¬(Region.mk (stack s).base 96).Contains a) :
      t.mem.cells a = v.mem.cells a := safety.1 a (stackEq.symm ▸ outside)
  have frame : StackFrame s t.mem := ⟨fun a outside =>
    (stable a (fun hit => outside (child_stack_contains hit))).trans (setup.frame.outside a outside),
    fun a => (safety.2 a).trans (setup.frame.perms a)⟩
  exact ⟨t,events,replay,⟨frame.loaded entry,abi.2.2.1,abi.1.trans setup.link⟩,abi.2.1.trans setup.sp,
    frame,(congrArg (fun r => r != 0#64) value).trans (fits_result entry setup),abi.2.2.2.1,stable,limit,done⟩

/-- Projection retaining the bounded admission-call interface. -/
theorem fits_run_bounded {s v : State} {call next : Site} (entry : Entry s enr) (children : CheckedChildren)
    (bound : childAt call = some .fits) (edge : BitVec.ofNat 64 (4*call.val)+4#64 = BitVec.ofNat 64 (4*next.val))
    (setup : FitsSetup s v enr next) :
    ∃ (t : State) (events : List (Observation .fits)),
      Replay s.pc (continuation s) v (events.map (Event.child .fits)) t ∧
      Cursor s next t ∧ t.sp = privateSP s ∧ StackFrame s t.mem ∧
      ((t.readReg64 .x0 != 0#64) =
        fits (view s) (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).2
          (v.readReg64 .x2) (v.readReg64 .x3)) ∧
      Discv5.IPFits.ARM64.Nonvolatile v t ∧
      (∀ a, ¬(Region.mk (stack s).base 96).Contains a → t.mem.cells a = v.mem.cells a) ∧ events.length ≤ 90264 := by
  obtain ⟨t,events,run,here,sp,frame,value,kept,stable,limit,_⟩ :=
    fits_run_bounded_recorded entry children bound edge setup
  exact ⟨t,events,run,here,sp,frame,value,kept,stable,limit⟩

theorem fits_run {s v : State} {call next : Site} (entry : Entry s enr) (children : CheckedChildren)
    (bound : childAt call = some .fits) (edge : BitVec.ofNat 64 (4*call.val)+4#64 = BitVec.ofNat 64 (4*next.val))
    (setup : FitsSetup s v enr next) :
    ∃ (t : State) (events : List (Observation .fits)),
      Replay s.pc (continuation s) v (events.map (Event.child .fits)) t ∧
      Cursor s next t ∧ t.sp = privateSP s ∧ StackFrame s t.mem ∧
      ((t.readReg64 .x0 != 0#64) =
        fits (view s) (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).2
          (v.readReg64 .x2) (v.readReg64 .x3)) ∧
      Discv5.IPFits.ARM64.Nonvolatile v t ∧
      (∀ a, ¬(Region.mk (stack s).base 96).Contains a → t.mem.cells a = v.mem.cells a) := by
  obtain ⟨t,events,run,here,sp,frame,value,kept,stable,_⟩ :=
    fits_run_bounded entry children bound edge setup
  exact ⟨t,events,run,here,sp,frame,value,kept,stable⟩

end Discv5.NodeAdd.ARM64
