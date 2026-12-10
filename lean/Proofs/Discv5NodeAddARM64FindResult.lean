import Proofs.Discv5NodeAddARM64FindEntry
import Proofs.Discv5NodeAddARM64Identifiers
import Proofs.Discv5NodeAddReference

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in)

set_option maxHeartbeats 1200000

theorem find_request {s u : State} (entry : Entry s enr) (phase : SelfPhase s u enr)
    {j : Nat} (bound : j < 32) :
    Discv5.NodeFind.ARM64.request (findLinked s u) j = idBytes (decodedRecord s enr).id j := by
  change u.mem.read8 (enrBase s + BitVec.ofNat 64 j) = idBytes _ j
  rw [show (decodedRecord s enr).id = Discv5.LogDistance.ARM64.readNodeId s.mem (enrBase s) from rfl,
    node_id_at _ _ bound]
  unfold Memory.read8
  have valid := entry.readValid (enrInput s) (by simp [readRegions])
  have same := phase.frame.regionCells entry (r := enrInput s) (by simp [readRegions]) (enr_not_stack s)
    (offset_in valid (show j < (enrInput s).size by change j < 128; omega))
  change u.mem.cells (enrBase s + BitVec.ofNat 64 j) = s.mem.cells (enrBase s + BitVec.ofNat 64 j) at same
  rw [same]

theorem find_qualifies {s u : State} (entry : Entry s enr) (phase : SelfPhase s u enr)
    {i : Nat} (bound : i < 442) :
    Discv5.NodeFind.qualifies (Discv5.NodeFind.ARM64.request (findLinked s u))
        (Discv5.NodeFind.ARM64.slotData (findLinked s u) i) =
      Discv5.NodeFind.qualifies (idBytes (decodedRecord s enr).id) ((view s).slots i).findView := by
  let m := u.mem
  let a := slotAddress (view s) i
  have same (j : Nat) (fit : j < 448) :
      m.cells (a + BitVec.ofNat 64 j) = s.mem.cells (a + BitVec.ofNat 64 j) :=
    phase.frame.regionCells entry (r := tableLoan s) (by simp [readRegions]) (table_not_stack s)
      (table_byte entry bound fit)
  unfold Discv5.NodeFind.qualifies Discv5.NodeFind.ARM64.slotData
  rw [find_table entry phase,find_slot_address]
  have marker : (Discv5.NodeFind.ARM64.readSlot m a).marker = ((view s).slots i).findView.marker :=
    by
      change m.read8 (a+104#64) = s.mem.read8 (a+104#64)
      unfold Memory.read8
      rw [same 104 (by decide)]
  rw [show (findLinked s u).mem = m from rfl,marker]
  congr 2
  unfold Discv5.Reference.byteEqual
  congr 1
  apply propext
  simp only [List.all_eq_true]
  have agrees (j : Nat) (member : j ∈ List.range Discv5.NodeFind.identifierSize) :
      ((Discv5.NodeFind.ARM64.readSlot m a).identifier j == Discv5.NodeFind.ARM64.request (findLinked s u) j) =
        (((view s).slots i).findView.identifier j == idBytes (decodedRecord s enr).id j) := by
    have fit : j < 32 := List.mem_range.mp member
    rw [find_request entry phase fit]
    change (m.read8 (a + 0#64 + BitVec.ofNat 64 j) == _) =
      (idBytes (Discv5.LogDistance.ARM64.readNodeId s.mem a) j == _)
    rw [BitVec.add_zero,node_id_at _ _ fit]
    unfold Memory.read8
    rw [same j (by omega)]
  exact ⟨fun h j hj => (agrees j hj).symm ▸ h j hj, fun h j hj => agrees j hj ▸ h j hj⟩

theorem find_search {s u : State} (entry : Entry s enr) (phase : SelfPhase s u enr)
    (start remaining : Nat) (bound : start + remaining ≤ 442) :
    Discv5.NodeFind.search (Discv5.NodeFind.ARM64.slotData (findLinked s u))
        (Discv5.NodeFind.ARM64.request (findLinked s u)) start remaining =
      Discv5.NodeFind.search (fun i => ((view s).slots i).findView)
        (idBytes (decodedRecord s enr).id) start remaining := by
  induction remaining generalizing start with
  | zero => rfl
  | succ n ih =>
    simp only [Discv5.NodeFind.search,find_qualifies entry phase (show start < 442 by omega)]
    split
    · rfl
    · exact ih (start + 1) (by omega)

theorem find_result {s u : State} (entry : Entry s enr) (phase : SelfPhase s u enr) :
    Discv5.NodeFind.ARM64.resultAddress (findLinked s u) =
      ((Discv5.NodeFind.reference (fun i => ((view s).slots i).findView)
        (idBytes (decodedRecord s enr).id)).map (slotAddress (view s))).getD 0 := by
  unfold Discv5.NodeFind.ARM64.resultAddress Discv5.NodeFind.reference
  rw [find_search entry phase 0 Discv5.NodeFind.slotCount (by decide),find_table entry phase]
  rw [show Discv5.NodeFind.ARM64.slotAddress (tableBase s) = slotAddress (view s) from
    funext (find_slot_address s)]

/-- Execute the real linked search and retain its first-return register and
memory guarantees for the caller. -/
theorem find_run_bounded_recorded {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (phase : SelfPhase s u enr) (foreign : (view s).localId ≠
      Discv5.LogDistance.ARM64.readNodeId s.mem (enrBase s)) :
    ∃ (t : State) (events : List (Observation .find)),
      Replay s.pc (continuation s) u
        (([19,20,21,22,23,24].map (marked s)) ++ events.map (Event.child .find)) t ∧
      Cursor s 25 t ∧ t.sp = privateSP s ∧ StackFrame s t.mem ∧
      t.readReg64 .x0 =
        ((Discv5.NodeFind.reference (fun i => ((view s).slots i).findView)
          (idBytes (decodedRecord s enr).id)).map (slotAddress (view s))).getD 0 ∧
      (∀ r, Discv5.NodeFind.ARM64.preservedRegister r = true →
        t.readReg64 (.gpr r) = (findLinked s u).readReg64 (.gpr r)) ∧
      (∀ a, ¬(Region.mk (stack s).base 96).Contains a →
        t.mem.cells a = u.mem.cells a) ∧
      (∀ j < 96, t.mem.canRead ((stack s).base + BitVec.ofNat 64 j) 1 = true) ∧ events.length ≤ 105658 ∧
      Discv5.NodeFind.ARM64.Completed (findLinked s u) t events := by
  let v := findLinked s u
  have ready := find_entry entry phase
  obtain ⟨t,events,done,bound,_,_,_⟩ := children.find.termination v ready
  have called : Replay s.pc (continuation s) v (events.map (Event.child .find)) t := by
    simpa only [List.append_nil] using
      (Replay.child (base:=s.pc) (stop:=continuation s) 24 rfl rfl rfl ready done (.done t))
  have result := children.find.reference v t events ready done
  rw [show Discv5.NodeFind.ARM64.resultAddress v = _ from find_result entry phase] at result
  have abi := children.find.abi v t events ready done
  have safety := children.find.memorySafety v t events ready done
  have stackEq : Discv5.NodeFind.ARM64.stack v = ⟨(stack s).base,96⟩ := by
    unfold Discv5.NodeFind.ARM64.stack
    rw [child_stack_base (show v.sp = privateSP s from phase.sp)]
  have stable (a : Address) (outside : ¬(Region.mk (stack s).base 96).Contains a) :
      t.mem.cells a = u.mem.cells a := safety.2.1 a (stackEq.symm ▸ outside)
  have frame : StackFrame s t.mem :=
    ⟨fun a outside => (stable a (fun hit => outside (child_stack_contains hit))).trans
      (phase.frame.outside a outside),fun a => (safety.2.2 a).trans (phase.frame.perms a)⟩
  have pc := abi.1.trans (site_edge s.pc 24 25 4#64 (by decide))
  have actual := Discv5.NodeFind.ARM64.verified_completed children.equal ready done
  have readable (j : Nat) (fit : j < 96) : t.mem.canRead ((stack s).base+BitVec.ofNat 64 j) 1 = true := by
    rw [actual.1.state.memory]
    exact Discv5.Bucket.ARM64.write_bytes_preserves_read _ _ _ _ _
      (StackFrame.childStackRead entry phase.lowerStack fit)
  exact ⟨t,events,(find_setup entry phase foreign).append called,
    ⟨frame.loaded entry,done.2.2,pc⟩,abi.2.1.trans phase.sp,frame,result,abi.2.2.2,stable,readable,bound,done⟩

/-- Projection retaining the bounded search interface. -/
theorem find_run_bounded {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (phase : SelfPhase s u enr) (foreign : (view s).localId ≠
      Discv5.LogDistance.ARM64.readNodeId s.mem (enrBase s)) :
    ∃ (t : State) (events : List (Observation .find)),
      Replay s.pc (continuation s) u
        (([19,20,21,22,23,24].map (marked s)) ++ events.map (Event.child .find)) t ∧
      Cursor s 25 t ∧ t.sp = privateSP s ∧ StackFrame s t.mem ∧
      t.readReg64 .x0 =
        ((Discv5.NodeFind.reference (fun i => ((view s).slots i).findView)
          (idBytes (decodedRecord s enr).id)).map (slotAddress (view s))).getD 0 ∧
      (∀ r, Discv5.NodeFind.ARM64.preservedRegister r = true →
        t.readReg64 (.gpr r) = (findLinked s u).readReg64 (.gpr r)) ∧
      (∀ a, ¬(Region.mk (stack s).base 96).Contains a →
        t.mem.cells a = u.mem.cells a) ∧
      (∀ j < 96, t.mem.canRead ((stack s).base + BitVec.ofNat 64 j) 1 = true) ∧ events.length ≤ 105658 := by
  obtain ⟨t,events,run,here,sp,frame,result,kept,stable,readable,bound,_⟩ :=
    find_run_bounded_recorded entry children phase foreign
  exact ⟨t,events,run,here,sp,frame,result,kept,stable,readable,bound⟩

theorem find_run {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (phase : SelfPhase s u enr) (foreign : (view s).localId ≠
      Discv5.LogDistance.ARM64.readNodeId s.mem (enrBase s)) :
    ∃ (t : State) (events : List (Observation .find)),
      Replay s.pc (continuation s) u
        (([19,20,21,22,23,24].map (marked s)) ++ events.map (Event.child .find)) t ∧
      Cursor s 25 t ∧ t.sp = privateSP s ∧ StackFrame s t.mem ∧
      t.readReg64 .x0 =
        ((Discv5.NodeFind.reference (fun i => ((view s).slots i).findView)
          (idBytes (decodedRecord s enr).id)).map (slotAddress (view s))).getD 0 ∧
      (∀ r, Discv5.NodeFind.ARM64.preservedRegister r = true →
        t.readReg64 (.gpr r) = (findLinked s u).readReg64 (.gpr r)) ∧
      (∀ a, ¬(Region.mk (stack s).base 96).Contains a →
        t.mem.cells a = u.mem.cells a) ∧
      (∀ j < 96, t.mem.canRead ((stack s).base + BitVec.ofNat 64 j) 1 = true) := by
  obtain ⟨t,events,run,here,sp,frame,result,kept,stable,readable,_⟩ :=
    find_run_bounded entry children phase foreign
  exact ⟨t,events,run,here,sp,frame,result,kept,stable,readable⟩

def findIndex (s : State) (enr : EthLib.Networking.Enr.Enr) : Option Nat :=
  Discv5.NodeFind.reference (fun i => ((view s).slots i).findView) (idBytes (decodedRecord s enr).id)

theorem saved_after_find {s u t : State} (entry : Entry s enr) (before : SavedFrame s u.mem)
    (frame : StackFrame s t.mem)
    (stable : ∀ a, ¬(Region.mk (stack s).base 96).Contains a → t.mem.cells a = u.mem.cells a) :
    SavedFrame s t.mem := by
  have cells (k j : Nat) (fit : k < 12) (byte : j < 8) :
      t.mem.cells (Discv5.Bucket.ARM64.slot (privateSP s) k + BitVec.ofNat 64 j) =
        u.mem.cells (Discv5.Bucket.ARM64.slot (privateSP s) k + BitVec.ofNat 64 j) := by
    apply stable
    intro hit
    apply past_child_frame entry hit (show 8*k+j < 128 by omega)
    unfold Discv5.Bucket.ARM64.slot
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact ⟨frame.loaded entry,
    fun k fit => (Discv5.ENREndpoint.ARM64.read64_same _ (cells k · fit ·)).trans (before.words k fit),
    fun k fit => (Discv5.ENREndpoint.ARM64.canRead_same _ _ (cells k · fit ·)).trans (before.grants k fit)⟩

open Discv5.Model.NodeCount.ARM64 (writeAt write_same)

def afterFindTest (initial s : State) : State :=
  let result := s.readReg64 .x0
  let a := writeAt s 21 result (sitePC initial.pc 26)
  a.setPC (sitePC initial.pc (if result = 0#64 then 40 else 27))

theorem find_test {initial s : State} (entry : Entry initial enr) (cursor : Cursor initial 25 s) :
    Replay initial.pc (continuation initial) s ([25,26].map (marked initial)) (afterFindTest initial s) ∧
      Cursor initial (if s.readReg64 .x0 = 0#64 then 40 else 27) (afterFindTest initial s) := by
  let a := writeAt s 21 (s.readReg64 .x0) (sitePC initial.pc 26)
  obtain ⟨first,next⟩ := cursor.move (j:=26) entry 21 0 (by decide) rfl (by decide)
  obtain ⟨branch,last⟩ := Cursor.zeroBranch (s:=a) (yes:=40) (no:=27)
    entry next 21 56#64 rfl (by decide) (by decide)
  change (Replay initial.pc (continuation initial) a [marked initial 26]
      (a.setPC (sitePC initial.pc (if a.readReg64 (.gpr 21) = 0#64 then 40 else 27)))) at branch
  have result : a.readReg64 (.gpr 21) = s.readReg64 .x0 := write_same _ _ _ _ (by decide)
  rw [result] at branch last
  exact ⟨first.append branch,last⟩

theorem slot_nonzero {s : State} (entry : Entry s enr) {i : Nat} (fit : i < 442) :
    slotAddress (view s) i ≠ 0#64 := by
  intro zero
  have inside := table_byte entry fit (off:=0) (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero,zero] at inside
  have base := inside.1
  change (tableBase s).toNat ≤ 0 at base
  exact table_nonzero entry (BitVec.eq_of_toNat_eq (by simpa using base))

theorem find_none_iff {s : State} (entry : Entry s enr) :
    ((findIndex s enr).map (slotAddress (view s))).getD 0 = 0#64 ↔
      findIndex s enr = none := by
  cases found : findIndex s enr with
  | none => simp
  | some i =>
    have fit : i < 442 := find_in_range (table:=(view s)) (record:=decodedRecord s enr) found
    simp [slot_nonzero entry fit]

end Discv5.NodeAdd.ARM64
