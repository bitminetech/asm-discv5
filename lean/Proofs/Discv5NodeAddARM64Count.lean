import Proofs.Discv5NodeAddARM64FitsRoute

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Reference.NodeCount (scanSlots prefix_succ prefix_oldest OldestSpec update)
open Discv5.Model.NodeCount.ARM64 (writeAt)

set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

theorem StackFrame.countImage {s : State} {m : Memory} (frame : StackFrame s m) (entry : Entry s enr) :
    Discv5.Model.NodeCount.ARM64.ImageLoaded (childPC s.pc .count) m := by
  intro i
  obtain ⟨aligned,exec,word⟩ := entry.countImage i
  refine ⟨aligned,(frame.exec _ _).trans exec,?_⟩
  exact (frame.childWord entry .count (by simp [codeRegions])
    (by change 4*i.val+4≤116; have := i.isLt; omega)).trans word

structure CountSetup (s v : State) (next : Site) : Prop where
  pc : v.pc = childPC s.pc .count
  link : v.readReg64 .lr = sitePC s.pc next
  ctx : v.readReg64 .x0 = scratchBase s
  sp : v.sp = privateSP s
  running : v.status = .Running
  frame : StackFrame s v.mem

theorem count_table {s v : State} {next : Site} (entry : Entry s enr) (setup : CountSetup s v next) :
    Discv5.Model.NodeCount.ARM64.tableBase v = tableBase s := by
  unfold Discv5.Model.NodeCount.ARM64.tableBase
  change v.mem.read64 (v.readReg64 .x0+8#64)+2096#64 = tableBase s
  rw [setup.ctx,setup.frame.statePointer entry]
  rfl

theorem count_entry {s v : State} {next : Site} (entry : Entry s enr) (setup : CountSetup s v next) :
    Discv5.Requirements.NodeCount.ARM64.Entry v := by
  have table := count_table entry setup
  have ret : Discv5.Requirements.NodeCount.ARM64.continuation v = sitePC s.pc next := setup.link
  have context : Discv5.Requirements.NodeCount.ARM64.scratch v = scratchBase s := setup.ctx
  have region := entry.readValid (scratch s) (by simp [readRegions])
  have tableExt := entry.tableExtent
  have caller : Discv5.Requirements.NodeCount.ARM64.codeExtent v = childCode s .count := by
    unfold Discv5.Requirements.NodeCount.ARM64.codeExtent childCode
    rw [setup.pc]
    rfl
  refine {
    loaded := setup.pc.symm ▸ setup.frame.countImage entry
    codeValid := caller.symm ▸ entry.textValid _ (by simp [codeRegions])
    live := setup.running
    scratchValid := ?_
    tableValid := ?_
    stateOffsetValid := ?_
    tableNonzero := table.symm ▸ table_nonzero entry
    scratchRead := ?_
    markerRead := ?_
    bucketRead := ?_
    addedRead := ?_
    stackAligned := setup.sp.symm ▸ local_aligned entry
    returnAligned := ret.symm ▸ (entry.ownImage next).1
    returnExecutable := ?_
    returnOutside := ?_
  }
  · change (Discv5.Requirements.NodeCount.ARM64.scratch v).toNat+16≤2^64
    rw [context]
    change (scratchBase s).toNat+32≤2^64 at region
    omega
  · change (Discv5.Model.NodeCount.ARM64.tableBase v).toNat+442*448≤2^64
    rw [table]
    exact entry.readValid (tableLoan s) (by simp [readRegions])
  · rw [context,setup.frame.statePointer entry]
    change (stateBase s).toNat+2096<2^64
    omega
  · rw [context]
    exact setup.frame.loanRead entry (r:=scratch s) (by simp [readRegions])
      (scratch_not_stack s) 8 8 (by change 8+8≤32; decide)
  · intro i fit
    rw [table]
    exact setup.frame.nodeRead entry fit (off:=104) (by decide)
  · intro i fit
    rw [table]
    exact setup.frame.nodeRead entry fit (off:=105) (by decide)
  · intro i fit
    rw [table]
    exact setup.frame.nodeRead entry fit (off:=120) (by decide)
  · rw [ret,setup.frame.exec]
    exact (entry.ownImage next).2.1
  · intro i same
    apply child_before_wrapper entry .count next
    rw [← ret,same,setup.pc]
    exact Discv5.Bucket.ARM64.offset_in (entry.textValid (childCode s .count) (by simp [codeRegions]))
      (by change 4*i.val<116; have := i.isLt; omega)

theorem count_slot {s v : State} {next : Site} (entry : Entry s enr) (setup : CountSetup s v next)
    {i : Nat} (fit : i<442) :
    Discv5.Model.NodeCount.ARM64.slotAt v.mem (Discv5.Model.NodeCount.ARM64.tableBase v) i =
      ((view s).slots i).countView := by
  rw [count_table entry setup]
  change (⟨v.mem.read8 (slotAddress (view s) i+BitVec.ofNat 64 104),
      v.mem.read8 (slotAddress (view s) i+BitVec.ofNat 64 105),
      v.mem.read64 (slotAddress (view s) i+BitVec.ofNat 64 120)⟩ :
      Discv5.Reference.NodeCount.Slot) = _
  rw [setup.frame.nodeByte entry fit (off:=104) (by decide),
    setup.frame.nodeByte entry fit (off:=105) (by decide),
    setup.frame.nodeWord entry fit (off:=120) (by decide)]
  rfl

theorem scan_agrees (left right : Nat → Discv5.Reference.NodeCount.Slot) (bucket kind : Address) (n : Nat)
    (equal : ∀ i<n, left i = right i) : scanSlots left bucket kind n = scanSlots right bucket kind n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefix_succ,prefix_succ,ih (fun i hi => equal i (by omega))]
    let acc := scanSlots right bucket kind n
    have oldest := prefix_oldest right bucket kind n
    change OldestSpec right bucket kind n acc.oldest at oldest
    change update left bucket kind acc n = update right bucket kind acc n
    unfold update
    dsimp only
    rw [equal n (by omega)]
    split
    · rfl
    · split
      · cases h : acc.oldest with
        | none => rfl
        | some i =>
          have valid : i<n := by rw [h] at oldest; exact oldest.1
          simp only [equal i (by omega)]
      · rfl

def countView (s : State) (bucket kind : Address) : Discv5.Reference.NodeCount.Result :=
  Discv5.Reference.NodeCount.count (fun i => ((view s).slots i).countView) bucket kind

def expectedCount (s : State) (bucket kind : Address) : Discv5.Requirements.NodeCount.ARM64.ABIResult :=
  let r := countView s bucket kind
  (BitVec.ofNat 64 r.count,Discv5.Reference.NodeCount.resultAddress (tableBase s) r.free,
    Discv5.Reference.NodeCount.resultAddress (tableBase s) r.oldest)

theorem count_result {s v : State} {next : Site} (entry : Entry s enr) (setup : CountSetup s v next) :
    Discv5.Requirements.NodeCount.ARM64.referenceResult v =
      expectedCount s (v.readReg64 .x1) (v.readReg64 .x2) := by
  have same := scan_agrees
    (Discv5.Model.NodeCount.ARM64.slotAt v.mem (Discv5.Model.NodeCount.ARM64.tableBase v))
    (fun i => ((view s).slots i).countView) (v.readReg64 .x1) (v.readReg64 .x2) 442
      (fun i fit => count_slot entry setup fit)
  change Discv5.Reference.NodeCount.count _ _ _ = countView _ _ _ at same
  let base := Discv5.Model.NodeCount.ARM64.tableBase v
  let raw := Discv5.Reference.NodeCount.count (Discv5.Model.NodeCount.ARM64.slotAt v.mem base)
    (v.readReg64 .x1) (v.readReg64 .x2)
  let counts := countView s (v.readReg64 .x1) (v.readReg64 .x2)
  change raw = counts at same
  change (BitVec.ofNat 64 raw.count,Discv5.Reference.NodeCount.resultAddress base raw.free,
    Discv5.Reference.NodeCount.resultAddress base raw.oldest) =
    (BitVec.ofNat 64 counts.count,Discv5.Reference.NodeCount.resultAddress (tableBase s) counts.free,
      Discv5.Reference.NodeCount.resultAddress (tableBase s) counts.oldest)
  rw [same,show base = tableBase s from count_table entry setup]

theorem count_run_bounded_recorded {s v : State} {call next : Site} (entry : Entry s enr) (children : CheckedChildren)
    (bound : childAt call = some .count)
    (edge : BitVec.ofNat 64 (4*call.val)+4#64 = BitVec.ofNat 64 (4*next.val))
    (setup : CountSetup s v next) :
    ∃ (t : State) (events : List (Observation .count)),
      Replay s.pc (continuation s) v (events.map (Event.child .count)) t ∧
      Cursor s next t ∧ t.sp = v.sp ∧ t.mem = v.mem ∧
      Discv5.Requirements.NodeCount.ARM64.returnValues t = expectedCount s (v.readReg64 .x1) (v.readReg64 .x2) ∧
      (∀ r : BitVec 5, ¬Discv5.Model.NodeCount.ARM64.clobbered r →
        t.readReg64 (.gpr r) = v.readReg64 (.gpr r)) ∧ events.length ≤ 7523 ∧
      Discv5.Requirements.NodeCount.ARM64.Completed v t events := by
  have ready := count_entry entry setup
  have link := setup.link.trans (site_edge s.pc _ _ 4#64 edge).symm
  obtain ⟨⟨t,events,done,_,limit⟩,_⟩ := children.count.termination v ready
  have replay : Replay s.pc (continuation s) v (events.map (Event.child .count)) t := by
    simpa only [List.append_nil] using
      (Replay.child (base:=s.pc) (stop:=continuation s) call bound setup.pc link ready done (.done t))
  change events.length ≤ 7523 at limit
  have abi := children.count.abi v t events ready done
  have memory := congrArg State.mem abi.2.1.ambientEq
  have status := (congrArg State.status abi.2.1.ambientEq).trans setup.running
  have result := (children.count.reference v t events ready done).trans (count_result entry setup)
  refine ⟨t,events,replay,⟨memory.symm ▸ setup.frame.loaded entry,status,abi.1.trans setup.link⟩,
    abi.2.2,memory,result,?_,limit,done⟩
  intro r untouched
  simp only [State.readReg64,abi.2.1.registers r untouched]

/-- Projection retaining the bounded count-call interface. -/
theorem count_run_bounded {s v : State} {call next : Site} (entry : Entry s enr) (children : CheckedChildren)
    (bound : childAt call = some .count)
    (edge : BitVec.ofNat 64 (4*call.val)+4#64 = BitVec.ofNat 64 (4*next.val))
    (setup : CountSetup s v next) :
    ∃ (t : State) (events : List (Observation .count)),
      Replay s.pc (continuation s) v (events.map (Event.child .count)) t ∧
      Cursor s next t ∧ t.sp = v.sp ∧ t.mem = v.mem ∧
      Discv5.Requirements.NodeCount.ARM64.returnValues t = expectedCount s (v.readReg64 .x1) (v.readReg64 .x2) ∧
      (∀ r : BitVec 5, ¬Discv5.Model.NodeCount.ARM64.clobbered r →
        t.readReg64 (.gpr r) = v.readReg64 (.gpr r)) ∧ events.length ≤ 7523 := by
  obtain ⟨t,events,run,cursor,sp,memory,value,kept,limit,_⟩ :=
    count_run_bounded_recorded entry children bound edge setup
  exact ⟨t,events,run,cursor,sp,memory,value,kept,limit⟩

theorem count_run {s v : State} {call next : Site} (entry : Entry s enr) (children : CheckedChildren)
    (bound : childAt call = some .count)
    (edge : BitVec.ofNat 64 (4*call.val)+4#64 = BitVec.ofNat 64 (4*next.val))
    (setup : CountSetup s v next) :
    ∃ (t : State) (events : List (Observation .count)),
      Replay s.pc (continuation s) v (events.map (Event.child .count)) t ∧
      Cursor s next t ∧ t.sp = v.sp ∧ t.mem = v.mem ∧
      Discv5.Requirements.NodeCount.ARM64.returnValues t = expectedCount s (v.readReg64 .x1) (v.readReg64 .x2) ∧
      (∀ r : BitVec 5, ¬Discv5.Model.NodeCount.ARM64.clobbered r →
        t.readReg64 (.gpr r) = v.readReg64 (.gpr r)) := by
  obtain ⟨t,events,run,cursor,sp,memory,value,kept,_⟩ := count_run_bounded entry children bound edge setup
  exact ⟨t,events,run,cursor,sp,memory,value,kept⟩

theorem Cursor.compareImm {initial s : State} {i j : Site} (entry : Entry initial enr)
    (cursor : Cursor initial i s) (left : BitVec 5) (value : BitVec 12)
    (code : instructions[i.val]! = .addSubImm .W64 .SUBS .xzr (.gpr left) value false)
    (edge : BitVec.ofNat 64 (4*i.val)+4#64 = BitVec.ofNat 64 (4*j.val)) :
    let flags := Discv5.Model.Closer.ARM64.compareFlags (s.readReg64 (.gpr left)) (value.zeroExtend 64)
    let t := (s.setPState flags).setPC (sitePC initial.pc j)
    Replay initial.pc (continuation initial) s [marked initial i] t ∧ Cursor initial j t := by
  let flags := Discv5.Model.Closer.ARM64.compareFlags (s.readReg64 (.gpr left)) (value.zeroExtend 64)
  have effect : (program initial.pc).evalInst instructions[i.val]! s =
      (s.setPState flags).setPC (sitePC initial.pc j) := by
    rw [code]
    change (s.setPState flags).setPC (s.pc+4#64) = _
    rw [cursor.pc,site_edge _ _ _ 4#64 edge]
  have path := cursor.retire entry effect rfl rfl rfl
  rw [code] at path
  change (Replay initial.pc (continuation initial) s [.caller ⟨s.pc,none,none⟩] _ ∧ Cursor initial j _) at path
  rwa [cursor.pc] at path

theorem Cursor.literalByte {initial s : State} {i j : Site} (entry : Entry initial enr) (here : Cursor initial i s)
    (dst : BitVec 5) (value : BitVec 16) (valid : dst ≠ 31#5)
    (code : instructions[i.val]! = .moveWide .W32 .MOVZ (.gpr dst) value 0)
    (edge : BitVec.ofNat 64 (4*i.val)+4#64 = BitVec.ofNat 64 (4*j.val)) :
    let t := writeAt s dst (value.zeroExtend 64) (sitePC initial.pc j)
    Replay initial.pc (continuation initial) s [marked initial i] t ∧ Cursor initial j t := by
  let t := writeAt s dst (value.zeroExtend 64) (sitePC initial.pc j)
  have step : (program initial.pc).evalInst instructions[i.val]! s = t := by
    rw [code]
    have evaluate :
        execInstWithSvc noSyscalls (.moveWide .W32 .MOVZ (.gpr dst) value 0) s =
          writeAt s dst (value.zeroExtend 64) (s.pc+4#64) := by
      simp [execInstWithSvc,State.writeReg,State.writeReg64,State.advancePC,State.setPC,writeAt,valid]
    change execInstWithSvc noSyscalls (.moveWide .W32 .MOVZ (.gpr dst) value 0) s = _
    rw [evaluate,here.pc,site_edge _ _ _ 4#64 edge]
  have result := here.retire (j:=j) entry step rfl rfl rfl
  rw [code] at result
  change (Replay initial.pc (continuation initial) s [.caller ⟨s.pc,none,none⟩] t ∧ Cursor initial j t) at result
  rwa [here.pc] at result

end Discv5.NodeAdd.ARM64
