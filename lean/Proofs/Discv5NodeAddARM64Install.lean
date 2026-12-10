import Proofs.Discv5NodeAddARM64Payload

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in write64_bytes wordBytes)
open Discv5.EntrySet.ARM64 (piece within_piece)
open Discv5.Model.NodeCount.ARM64 (writeAt write_same)

set_option maxHeartbeats 2300000
set_option maxRecDepth 10000

theorem refresh_in_header {s : State} (entry : Entry s enr) {a : Address}
    (inside : (refreshLoan s).Contains a) : (stateHeader s).Contains a := by
  have stable : (refreshLoan s).base.toNat = (stateBase s).toNat+168 := by
    have extent := entry.tableExtent
    change (stateBase s+168#64).toNat = (stateBase s).toNat+168
    rw [BitVec.toNat_add,show (168#64).toNat=168 from rfl,Nat.mod_eq_of_lt (by omega)]
  change (refreshLoan s).base.toNat≤a.toNat ∧ a.toNat<(refreshLoan s).base.toNat+8 at inside
  change (stateBase s).toNat≤a.toNat ∧ a.toNat<(stateBase s).toNat+2096
  rw [stable] at inside
  omega

theorem refresh_apart {s : State} (entry : Entry s enr) {i : Nat} (fit : i<442) :
    (refreshLoan s).Disjoint (selectedRegion s i) := by
  intro a timer row
  have early := (refresh_in_header entry timer).2
  have late := (selected_table entry fit row).1
  have span := entry.tableExtent
  change a.toNat < (stateBase s).toNat+2096 at early
  change (stateBase s+2096#64).toNat≤a.toNat at late
  rw [BitVec.toNat_add,show (2096#64).toNat=2096 from rfl,Nat.mod_eq_of_lt (by omega)] at late
  omega

structure InstallPhase (s u : State) (site : Site) (i : Nat) (bucket : Address) : Prop where
  run : CopyPhase s u site i
  header : u.readReg64 (.gpr 28) = scratchBase s
  marker : u.readReg64 (.gpr 23) = (chosenKind s bucket).zeroExtend 64
  bucketReg : u.readReg64 (.gpr 22) = bucket
  refresh : ∀ a, (refreshLoan s).Contains a → u.mem.cells a=s.mem.cells a

theorem clear_slot_bounded_recorded {s u : State} {bucket : Address} (entry : Entry s enr) (children : CheckedChildren)
    (phase : Selected s u bucket) {i : Nat} (chosen : chosenSlot s bucket = some i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ InstallPhase s t 73 i bucket ∧
      t.mem = Discv5.Zero.ARM64.fill u.mem (slotAddress (view s) i) 448 ∧ CommitEvents s events ∧ events.length ≤ 1801 := by
  obtain ⟨t,events,ran,pc,live,sp,exactMem,_,stable,perms,keep,done,limit⟩ := zero_run_bounded_recorded entry children phase chosen
  have fit := chosen_in_range chosen
  have outside (a : Address) (selected : ¬(selectedRegion s i).Contains a) : t.mem.cells a=u.mem.cells a := by
    apply stable
    intro inside
    obtain ⟨j,jf,rfl⟩ := inside
    exact selected (offset_in (slot_region entry fit) jf)
  have frame := phase.frame.commit.update perms (fun a row _ => outside a row)
  have stackStable := slot_write_keeps_upper entry fit outside
  have same := endpoint_cells_agree entry stackStable
  refine ⟨t,_,ran,⟨⟨⟨frame.loaded entry fit,live,pc⟩,sp,frame,
    saved_after_commit entry frame fit phase.saved stackStable,
    (endpoint_readback same).trans phase.endpoint,
    (Discv5.ENREndpoint.ARM64.canRead_same _ _ same).trans phase.endpointRead,?_,?_,?_⟩,?_,?_,?_,?_⟩,exactMem,.append (.marked _) (.zero phase chosen done),?_⟩
  · exact (keep 19 (by decide) (by decide) (by decide)).trans phase.remote
  · exact (keep 20 (by decide) (by decide) (by decide)).trans phase.record
  · exact (keep 21 (by decide) (by decide) (by decide)).trans (phase.selection.trans (by rw [chosen]; rfl))
  · exact (keep 28 (by decide) (by decide) (by decide)).trans phase.header
  · exact (keep 23 (by decide) (by decide) (by decide)).trans phase.marker
  · exact (keep 22 (by decide) (by decide) (by decide)).trans phase.bucketReg
  · intro a within
    exact (outside a (refresh_apart entry fit a within)).trans
      (phase.frame.regionCells entry (by simp [readRegions]) (prefix_not_stack s) (refresh_in_header entry within))
  · simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]
    omega

theorem clear_slot_bounded {s u : State} {bucket : Address} (entry : Entry s enr) (children : CheckedChildren)
    (phase : Selected s u bucket) {i : Nat} (chosen : chosenSlot s bucket = some i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ InstallPhase s t 73 i bucket ∧
      t.mem = Discv5.Zero.ARM64.fill u.mem (slotAddress (view s) i) 448 ∧ events.length ≤ 1801 := by
  obtain ⟨t,events,run,phase,memory,_,bound⟩ := clear_slot_bounded_recorded entry children phase chosen
  exact ⟨t,events,run,phase,memory,bound⟩

theorem clear_slot {s u : State} {bucket : Address} (entry : Entry s enr) (children : CheckedChildren)
    (phase : Selected s u bucket) {i : Nat} (chosen : chosenSlot s bucket = some i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ InstallPhase s t 73 i bucket ∧
      t.mem = Discv5.Zero.ARM64.fill u.mem (slotAddress (view s) i) 448 := by
  obtain ⟨t,events,run,phase,memory,_⟩ := clear_slot_bounded entry children phase chosen
  exact ⟨t,events,run,phase,memory⟩

theorem CopyPhase.afterByte {s u : State} {i off : Nat} {site next : Site}
    (entry : Entry s enr) (fit : i<442) (space : off+1≤448) (phase : CopyPhase s u site i)
    (value : BitVec 8)
    (cursor : Cursor s next (patchedPC u
      (u.mem.write8 (slotAddress (view s) i+BitVec.ofNat 64 off) value) (sitePC s.pc next))) :
    CopyPhase s (patchedPC u (u.mem.write8 (slotAddress (view s) i+BitVec.ofNat 64 off) value)
      (sitePC s.pc next)) next i := by
  let address := slotAddress (view s) i+BitVec.ofNat 64 off
  let m := u.mem.write8 address value
  have frame := phase.frame.nodeByte entry fit space value
  have stable (a : Address) (away : ¬(selectedRegion s i).Contains a) : m.cells a=u.mem.cells a := by
    change (u.mem.writeBytes address [value]).cells a=u.mem.cells a
    apply Discv5.Copy.ARM64.writeBytes_outside
    intro span
    exact away (within_piece (selectedRegion s i) (slot_region entry fit) space span)
  have stackStable := slot_write_keeps_upper entry fit stable
  have same := endpoint_cells_agree entry stackStable
  exact ⟨cursor,phase.sp,frame,saved_after_commit entry frame fit phase.saved stackStable,
    (endpoint_readback same).trans phase.endpoint,
    (Discv5.ENREndpoint.ARM64.canRead_same _ _ same).trans phase.endpointRead,
    phase.remote,phase.record,phase.chosen⟩

def tagSlot (s : State) (i : Nat) (bucket : Address) (m : Memory) : Memory :=
  (m.write8 (slotAddress (view s) i+104#64) (chosenKind s bucket)).write8
    (slotAddress (view s) i+105#64) (bucket.truncate 8)

theorem chosenKind_byte (s : State) (bucket : Address) :
    ((chosenKind s bucket).zeroExtend 64).truncate 8 = chosenKind s bucket := by
  unfold chosenKind
  split <;> rfl

theorem tag_slot_bounded_recorded {s u : State} {i : Nat} {bucket : Address}
    (entry : Entry s enr) (fit : i<442) (phase : InstallPhase s u 73 i bucket) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ InstallPhase s t 75 i bucket ∧
      t.mem = tagSlot s i bucket u.mem ∧ CommitEvents s events ∧ events.length ≤ 2 := by
  have w1 : u.mem.canWrite (u.readReg64 (.gpr 21)+104#64) 1 = true := by
    rw [phase.run.chosen]
    exact phase.run.frame.nodeWritable entry fit (off:=104) (by decide)
  have l1 : ImageLoaded s.pc (u.mem.write8 (u.readReg64 (.gpr 21)+104#64) ((u.readReg64 (.gpr 23)).truncate 8)) := by
    rw [phase.run.chosen,phase.marker,chosenKind_byte]
    exact (phase.run.frame.nodeByte entry fit (off:=104) (by decide) (chosenKind s bucket)).loaded entry fit
  obtain ⟨step1,at74⟩ := phase.run.cursor.storeByte (j:=74) entry 23 21 104#64 w1 rfl (by decide) l1
  rw [phase.run.chosen,phase.marker,chosenKind_byte] at step1 at74
  let v := patchedPC u (u.mem.write8 (slotAddress (view s) i+104#64) (chosenKind s bucket)) (sitePC s.pc 74)
  have stage : CopyPhase s v 74 i := phase.run.afterByte entry fit (off:=104) (by decide) _ at74
  have w2 : v.mem.canWrite (v.readReg64 (.gpr 21)+105#64) 1 = true := by
    rw [stage.chosen]
    exact stage.frame.nodeWritable entry fit (off:=105) (by decide)
  have held : v.readReg64 (.gpr 22)=bucket := phase.bucketReg
  have l2 : ImageLoaded s.pc (v.mem.write8 (v.readReg64 (.gpr 21)+105#64) ((v.readReg64 (.gpr 22)).truncate 8)) := by
    rw [stage.chosen,held]
    exact (stage.frame.nodeByte entry fit (off:=105) (by decide) (bucket.truncate 8)).loaded entry fit
  obtain ⟨step2,at75⟩ := stage.cursor.storeByte (j:=75) entry 22 21 105#64 w2 rfl (by decide) l2
  rw [stage.chosen,held] at step2 at75
  have stable (off : Nat) (bound : off<448) (m : Memory) (byte : BitVec 8) (a : Address)
      (timer : (refreshLoan s).Contains a) :
      (m.write8 (slotAddress (view s) i+BitVec.ofNat 64 off) byte).cells a = m.cells a := by
    change (m.writeBytes (slotAddress (view s) i+BitVec.ofNat 64 off) [byte]).cells a=m.cells a
    apply Discv5.Copy.ARM64.writeBytes_outside
    intro inside
    exact refresh_apart entry fit a timer (within_piece (selectedRegion s i) (slot_region entry fit)
      (off:=off) (width:=1) (by change off+1≤448; omega) inside)
  exact ⟨_,_,step1.append step2,⟨stage.afterByte entry fit (off:=105) (by decide) _ at75,
    phase.header,phase.marker,phase.bucketReg,fun a timer =>
      (stable 105 (by decide) _ _ a timer).trans
        ((stable 104 (by decide) _ _ a timer).trans (phase.refresh a timer))⟩,rfl,.append (.writeSlotByte 73 i 104 fit (by decide)) (.writeSlotByte 74 i 105 fit (by decide)),by simp⟩

theorem tag_slot_bounded {s u : State} {i : Nat} {bucket : Address}
    (entry : Entry s enr) (fit : i<442) (phase : InstallPhase s u 73 i bucket) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ InstallPhase s t 75 i bucket ∧
      t.mem = tagSlot s i bucket u.mem ∧ events.length ≤ 2 := by
  obtain ⟨t,events,run,phase,memory,_,bound⟩ := tag_slot_bounded_recorded entry fit phase
  exact ⟨t,events,run,phase,memory,bound⟩

theorem tag_slot {s u : State} {i : Nat} {bucket : Address}
    (entry : Entry s enr) (fit : i<442) (phase : InstallPhase s u 73 i bucket) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ InstallPhase s t 75 i bucket ∧
      t.mem = tagSlot s i bucket u.mem := by
  obtain ⟨t,events,run,phase,memory,_⟩ := tag_slot_bounded entry fit phase
  exact ⟨t,events,run,phase,memory⟩

end Discv5.NodeAdd.ARM64
