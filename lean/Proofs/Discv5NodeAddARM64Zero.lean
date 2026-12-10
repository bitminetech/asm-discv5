import Proofs.Discv5NodeAddARM64Select
import Proofs.Discv5ZeroARM64Replay

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt)
open Discv5.Reference.NodeCount (resultAddress)
open Discv5.Bucket.ARM64 (offset_in)
open Discv5.EntrySet.ARM64 (piece piece_valid within_piece)

set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

theorem chosen_in_range {s : State} {bucket : Address} {i : Nat}
    (chosen : chosenSlot s bucket = some i) : i<442 := by
  unfold chosenSlot at chosen
  split at chosen
  · exact (free_index (table:=(view s)) chosen).1
  · dsimp only at chosen
    split at chosen
    · exact (free_index (table:=(view s)) chosen).1
    · exact (oldest_index (table:=(view s)) chosen).1

theorem slot_region {s : State} (entry : Entry s enr) {i : Nat} (fit : i<442) :
    (Region.mk (slotAddress (view s) i) 448).Valid := by
  have valid := entry.readValid (tableLoan s) (by simp [readRegions])
  have a := piece_valid (tableLoan s) valid (off:=448*i) (width:=448)
    (by change 448*i+448≤442*448; omega) (by change 448*i<442*448; omega)
  change (nodePiece s i 0 448).Valid at a
  unfold Region.Valid at a
  rw [node_piece_base,BitVec.add_zero] at a
  exact a

theorem slot_inside {s : State} (entry : Entry s enr) {i : Nat} (fit : i<442)
    {a : Address} (within : Discv5.Zero.ARM64.Within (slotAddress (view s) i) 448 a) :
    (tableLoan s).Contains a := by
  obtain ⟨j,small,rfl⟩ := within
  exact table_byte entry fit small

theorem StackFrame.zeroImage {s : State} {m : Memory} (frame : StackFrame s m) (entry : Entry s enr) :
    Discv5.Zero.ARM64.ImageLoaded (childPC s.pc .zero) m := by
  intro i
  obtain ⟨aligned,exec,word⟩ := entry.zeroImage i
  refine ⟨aligned,(frame.exec _ _).trans exec,?_⟩
  exact (frame.childWord entry .zero (by simp [codeRegions])
    (by change 4*i.val+4≤40; have := i.isLt; omega)).trans word

theorem frame_canWrite {s : State} {m : Memory} (perms : ∀ a, m.perm a=s.mem.perm a)
    {r : Region} (grant : s.mem.canWrite r.base r.size = true) {off width : Nat} (fit : off+width≤r.size) :
    m.canWrite (piece r off width).base width = true := by
  have agree (a : Address) (n : Nat) :
      m.allPerm (fun p => p.w && !p.x) a n = s.mem.allPerm (fun p => p.w && !p.x) a n := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih => simp only [Memory.allPerm,perms,ih]
  unfold Memory.canWrite
  rw [agree]
  exact Discv5.EntrySet.ARM64.write_piece s.mem r fit grant

theorem StackFrame.slotWritable {s : State} {m : Memory} (frame : StackFrame s m) (entry : Entry s enr)
    {i : Nat} (fit : i<442) :
    m.canWrite (slotAddress (view s) i) 448 = true := by
  have h := frame_canWrite frame.perms (r:=tableLoan s) (entry.writeGrant _ (by simp [writeRegions]))
    (off:=448*i) (width:=448) (by change 448*i+448≤442*448; omega)
  change m.canWrite (nodePiece s i 0 448).base 448 = true at h
  rwa [node_piece_base,BitVec.add_zero] at h

def zeroLinked (s u : State) (i : Nat) : State :=
  let a := writeAt u 0 0#64 (sitePC s.pc 69)
  let b := a.setPC (sitePC s.pc 70)
  let c := writeAt b 0 (slotAddress (view s) i) (sitePC s.pc 71)
  let d := writeAt c 1 448#64 (sitePC s.pc 72)
  linked s d 72 (childPC s.pc .zero)

theorem select_test {s u : State} {bucket : Address} (entry : Entry s enr) (phase : Selected s u bucket) :
    let a := writeAt u 0 0#64 (sitePC s.pc 69)
    let next := if chosenSlot s bucket = none then (104 : Site) else 70
    Replay s.pc (continuation s) u ([68,69].map (marked s)) (a.setPC (sitePC s.pc next)) ∧
      Cursor s next (a.setPC (sitePC s.pc next)) := by
  obtain ⟨zero,at69⟩ := phase.cursor.literal (j:=69) entry 0 0 (by decide) rfl (by decide)
  let a := writeAt u 0 0#64 (sitePC s.pc 69)
  have next : Cursor s 69 a := at69
  obtain ⟨test,after⟩ := Cursor.zeroBranch (yes:=104) (no:=70) entry next 21 140#64 rfl (by decide) (by decide)
  have selected : a.readReg64 (.gpr 21) = resultAddress (tableBase s) (chosenSlot s bucket) :=
    rfl.trans phase.selection
  rw [selected] at test after
  cases representative : chosenSlot s bucket with
  | none =>
    rw [representative] at test after
    simpa only [resultAddress,if_pos (by rfl : (0#64) = 0#64)] using And.intro (zero.append test) after
  | some i =>
    have nonzero : resultAddress (tableBase s) (some i) ≠ 0#64 := slot_nonzero entry (chosen_in_range representative)
    rw [representative,if_neg nonzero] at test after
    exact ⟨zero.append test,after⟩

theorem reject_no_slot {s u : State} {bucket : Address} (entry : Entry s enr) (phase : Selected s u bucket)
    (absent : chosenSlot s bucket = none) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ t.pc=continuation s ∧ t.status=.Running ∧
      t.readReg64 .x0=0#64 ∧ StackFrame s t.mem ∧ t.sp=s.sp ∧
      (∀ r : BitVec 5, 19≤r.toNat → r.toNat≤30 → t.readReg64 (.gpr r)=s.readReg64 (.gpr r)) := by
  obtain ⟨first,next⟩ := select_test entry phase
  rw [if_pos absent] at first next
  let a := (writeAt u 0 0#64 (sitePC s.pc 69)).setPC (sitePC s.pc 104)
  have cursor : AfterCursor s 104 a := ⟨next.pc,next.running,phase.saved,phase.sp⟩
  obtain ⟨t,tail,pc,sp,live,memory,last,abi,_,_⟩ := finish entry cursor
  exact ⟨t,_,first.append tail,pc,live,last.trans
    (Discv5.Model.NodeCount.ARM64.write_same _ 0 0 (sitePC s.pc 69) (by decide)),
    memory.symm ▸ phase.frame,sp,abi⟩

theorem zero_setup {s u : State} {bucket : Address} (entry : Entry s enr) (phase : Selected s u bucket)
    {i : Nat} (chosen : chosenSlot s bucket = some i) :
    Replay s.pc (continuation s) u ([68,69,70,71,72].map (marked s)) (zeroLinked s u i) := by
  obtain ⟨path,next⟩ := select_test entry phase
  have existsSlot : chosenSlot s bucket ≠ none := by rw [chosen]; simp
  rw [if_neg existsSlot] at path next
  let a := (writeAt u 0 0#64 (sitePC s.pc 69)).setPC (sitePC s.pc 70)
  have here : Cursor s 70 a := next
  obtain ⟨copy,at71⟩ := here.move (j:=71) entry 0 21 (by decide) rfl (by decide)
  have selection : a.readReg64 (.gpr 21) = slotAddress (view s) i := by
    change u.readReg64 (.gpr 21) = _
    rw [phase.selection,chosen]
    rfl
  rw [selection] at copy at71
  obtain ⟨size,at72⟩ := at71.literal (j:=72) entry 1 448 (by decide) rfl (by decide)
  have target := (call_destination s.pc (i:=72) (callee:=.zero) (delta:=-9008#64) (by decide)).2.2
  exact path.append (copy.append (size.append (at72.link entry (-9008#64) _ rfl target)))

theorem zero_entry {s u : State} {bucket : Address} (entry : Entry s enr) (phase : Selected s u bucket)
    {i : Nat} (chosen : chosenSlot s bucket = some i) :
    Discv5.Zero.ARM64.Entry (zeroLinked s u i) := by
  let v := zeroLinked s u i
  have fit := chosen_in_range chosen
  have ret : Discv5.Zero.ARM64.continuation v = sitePC s.pc 73 := site_edge _ 72 73 4#64 (by decide)
  have codeValid := entry.textValid (childCode s .zero) (by simp [codeRegions])
  refine ⟨⟨⟨phase.frame.zeroImage entry,phase.cursor.running,?_⟩,rfl,
    phase.frame.slotWritable entry fit,?_⟩,codeValid,slot_region entry fit,
    phase.sp.symm ▸ local_aligned entry,ret.symm ▸ (entry.ownImage 73).1,?_⟩
  · rw [ret]
    intro inside
    obtain ⟨j,bound,equal⟩ := inside
    apply child_before_wrapper entry .zero 73
    rw [equal]
    exact offset_in codeValid bound
  · intro a code slot
    have read : (childCode s .zero).Contains a := by
      obtain ⟨j,bound,rfl⟩ := code
      exact offset_in codeValid bound
    exact entry.portableSeparate (tableLoan s) (by simp) (childCode s .zero)
      (by simp [codeRegions]) _ (slot_inside entry fit slot) read
  · change u.mem.canExec (Discv5.Zero.ARM64.continuation v) 4 = true
    rw [ret,phase.frame.exec]
    exact (entry.ownImage 73).2.1

theorem zero_run_bounded_recorded {s u : State} {bucket : Address} (entry : Entry s enr) (children : CheckedChildren)
    (phase : Selected s u bucket) {i : Nat} (chosen : chosenSlot s bucket = some i) :
    ∃ (t : State) (events : List (Observation .zero)),
      Replay s.pc (continuation s) u (([68,69,70,71,72].map (marked s)) ++ events.map (Event.child .zero)) t ∧
      t.pc = sitePC s.pc 73 ∧ t.status=.Running ∧ t.sp=privateSP s ∧
      t.mem = Discv5.Zero.ARM64.fill u.mem (slotAddress (view s) i) 448 ∧
      (∀ j<448, t.mem.read8 (slotAddress (view s) i+BitVec.ofNat 64 j)=0#8) ∧
      (∀ a, ¬Discv5.Zero.ARM64.Within (slotAddress (view s) i) 448 a → t.mem.cells a=u.mem.cells a) ∧
      (∀ a, t.mem.perm a=u.mem.perm a) ∧
      (∀ r : BitVec 5, r≠0#5 → r≠1#5 → r≠30#5 → t.readReg64 (.gpr r)=u.readReg64 (.gpr r)) ∧ Discv5.Zero.ARM64.Completed (zeroLinked s u i) t events ∧ events.length ≤ 1796 := by
  let v := zeroLinked s u i
  have ready := zero_entry entry phase chosen
  obtain ⟨t,events,called,done⟩ := invoke_child (initial:=s) (s:=v) children 72
    (kind:=.zero) rfl rfl rfl ready
  have ret : Discv5.Zero.ARM64.continuation v = sitePC s.pc 73 := site_edge _ 72 73 4#64 (by decide)
  have abi := children.zero.abi v t events ready done
  have safety := children.zero.memorySafety v t events ready done
  have result := (children.zero.reference v t events ready done).2
  obtain ⟨w,actual,returned,kept,mem,_,_⟩ := Discv5.Zero.ARM64.wholeCall ready.cursor rfl
  obtain ⟨q,trace,_,_,limit,unique⟩ := children.zero.termination v ready
  have traceBound : events.length ≤ 1796 := by
    rw [(unique t events done).2]
    change trace.length ≤ 1796 at limit
    exact limit
  have same := (unique t events done).1.trans ((unique w _ ⟨actual,returned,
    (Discv5.Zero.ARM64.kept_status kept).trans phase.cursor.running⟩).1).symm
  have exactMemory : t.mem = Discv5.Zero.ARM64.fill u.mem (slotAddress (view s) i) 448 :=
    (congrArg State.mem same).trans mem
  refine ⟨t,events,(zero_setup entry phase chosen).append called,abi.1.trans ret,done.2.2,
    (congrArg State.sp abi.2).trans phase.sp,exactMemory,?_,safety.2.1,safety.2.2,?_,done,traceBound⟩
  · intro j fit
    have actual := result (slotAddress (view s) i+BitVec.ofNat 64 j)
    change _ = Discv5.Zero.reference _ (slotAddress (view s) i) 448 _ at actual
    rw [actual]
    have inside := offset_in (slot_region entry (chosen_in_range chosen)) fit
    unfold Discv5.Zero.reference
    exact if_pos inside
  · intro r other0 other1 link
    have kept := congrArg (fun st : State => st.regs.read r) abi.2
    simp only [Discv5.Zero.ARM64.kept,RegFile.read,other0,other1,or_self,if_false] at kept
    have args : v.regs.read r = u.regs.read r := by
      simp [v,zeroLinked,linked,writeAt,State.writeReg64,State.setPC,RegFile.read,RegFile.write,
        other0,other1,link]
    change v.regs.regs r = u.regs.regs r at args
    simp only [State.readReg64,RegFile.read,kept,args]

theorem zero_run_bounded {s u : State} {bucket : Address} (entry : Entry s enr) (children : CheckedChildren)
    (phase : Selected s u bucket) {i : Nat} (chosen : chosenSlot s bucket = some i) :
    ∃ (t : State) (events : List (Observation .zero)),
      Replay s.pc (continuation s) u (([68,69,70,71,72].map (marked s)) ++ events.map (Event.child .zero)) t ∧
      t.pc = sitePC s.pc 73 ∧ t.status=.Running ∧ t.sp=privateSP s ∧
      t.mem = Discv5.Zero.ARM64.fill u.mem (slotAddress (view s) i) 448 ∧
      (∀ j<448, t.mem.read8 (slotAddress (view s) i+BitVec.ofNat 64 j)=0#8) ∧
      (∀ a, ¬Discv5.Zero.ARM64.Within (slotAddress (view s) i) 448 a → t.mem.cells a=u.mem.cells a) ∧
      (∀ a, t.mem.perm a=u.mem.perm a) ∧
      (∀ r : BitVec 5, r≠0#5 → r≠1#5 → r≠30#5 → t.readReg64 (.gpr r)=u.readReg64 (.gpr r)) ∧ events.length ≤ 1796 := by
  obtain ⟨t,events,run,pc,live,sp,memory,zero,stable,perms,keep,_,bound⟩ :=
    zero_run_bounded_recorded entry children phase chosen
  exact ⟨t,events,run,pc,live,sp,memory,zero,stable,perms,keep,bound⟩

theorem zero_run {s u : State} {bucket : Address} (entry : Entry s enr) (children : CheckedChildren)
    (phase : Selected s u bucket) {i : Nat} (chosen : chosenSlot s bucket = some i) :
    ∃ (t : State) (events : List (Observation .zero)),
      Replay s.pc (continuation s) u (([68,69,70,71,72].map (marked s)) ++ events.map (Event.child .zero)) t ∧
      t.pc = sitePC s.pc 73 ∧ t.status=.Running ∧ t.sp=privateSP s ∧
      t.mem = Discv5.Zero.ARM64.fill u.mem (slotAddress (view s) i) 448 ∧
      (∀ j<448, t.mem.read8 (slotAddress (view s) i+BitVec.ofNat 64 j)=0#8) ∧
      (∀ a, ¬Discv5.Zero.ARM64.Within (slotAddress (view s) i) 448 a → t.mem.cells a=u.mem.cells a) ∧
      (∀ a, t.mem.perm a=u.mem.perm a) ∧
      (∀ r : BitVec 5, r≠0#5 → r≠1#5 → r≠30#5 → t.readReg64 (.gpr r)=u.readReg64 (.gpr r)) := by
  obtain ⟨t,events,run,pc,live,sp,memory,zero,stable,perms,keep,_⟩ := zero_run_bounded entry children phase chosen
  exact ⟨t,events,run,pc,live,sp,memory,zero,stable,perms,keep⟩

end Discv5.NodeAdd.ARM64
