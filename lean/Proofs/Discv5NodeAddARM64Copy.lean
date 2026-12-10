import Proofs.Discv5NodeAddARM64CommitFrame
import Proofs.Discv5CopyARM64Replay
import Equal.Discv5CopyARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in)
open Discv5.EntrySet.ARM64 (piece piece_valid read_piece within_piece)

set_option maxHeartbeats 2000000
set_option maxRecDepth 9500

structure CopyLoan (s : State) (i : Nat) (m : Memory) (source : Region) : Prop where
  valid : source.Valid
  read : m.canRead source.base source.size = true
  separate : source.Disjoint (selectedRegion s i)

theorem CommitFrame.copyInput {s : State} {i : Nat} {m : Memory} (frame : CommitFrame s i m)
    (entry : Entry s enr) (fit : i<442) {r : Region} (inRead : r ∈ readRegions s) (other : r ≠ stack s)
    (independent : r ∈ [scratch s,enrInput s,recordHeader s,recordPayload s,stack s] ++ codeRegions s)
    {off len : Nat} (width : off+len≤r.size) (base : off<r.size) :
    CopyLoan s i m (piece r off len) := by
  have valid := entry.readValid r inRead
  refine ⟨piece_valid r valid width base,frame.loanRead entry fit inRead other independent off len width,?_⟩
  intro a inside selected
  have inLoan := within_piece r valid width (contains_within inside)
  exact entry.portableSeparate (tableLoan s) (by simp) r independent a (selected_table entry fit selected) inLoan

theorem copy_spill {s : State} {i : Nat} {m : Memory} (entry : Entry s enr) (fit : i<442)
    (read : m.canRead (endpointBase s) 32 = true) : CopyLoan s i m (endpointSpill s) := by
  refine ⟨endpoint_spill_valid entry,read,?_⟩
  intro a inside selected
  exact entry.stackSeparate (tableLoan s) (by simp [readRegions]) (table_not_stack s) a
    (endpoint_in_stack entry inside) (selected_table entry fit selected)

structure CopySetup (s v : State) (i : Nat) (off : Nat) (src : Region) (next : Site) : Prop where
  pc : v.pc = childPC s.pc .copy
  link : v.readReg64 .lr = sitePC s.pc next
  sp : v.sp = privateSP s
  live : v.status = .Running
  destination : v.readReg64 .x0 = slotAddress (view s) i + BitVec.ofNat 64 off
  source : v.readReg64 .x1 = src.base
  size : (v.readReg64 .x2).toNat = src.size
  frame : CommitFrame s i v.mem
  input : CopyLoan s i v.mem src

theorem copy_entry {s v : State} {i off : Nat} {src : Region} {next : Site} (entry : Entry s enr)
    (fit : i<442) (space : off+src.size≤448) (base : off<448)
    (setup : CopySetup s v i off src next) : Discv5.Copy.ARM64.Entry v := by
  have codeValid := entry.textValid (childCode s .copy) (by simp [codeRegions])
  have dstValid : (Region.mk (slotAddress (view s) i+BitVec.ofNat 64 off) src.size).Valid :=
    piece_valid (selectedRegion s i) (slot_region entry fit) space base
  have link : Discv5.Copy.ARM64.continuation v = sitePC s.pc next := setup.link
  have codeEq : (⟨v.pc,48⟩ : Region) = childCode s .copy := by rw [setup.pc]; rfl
  refine ⟨⟨⟨setup.pc.symm ▸ setup.frame.copyImage entry fit,setup.live,?_⟩,rfl,?_,?_,?_,?_⟩,
    codeEq.symm ▸ codeValid,?_,?_,setup.sp.symm ▸ local_aligned entry,
    link.symm ▸ (entry.ownImage next).1,?_⟩
  · rw [link,setup.pc]
    intro existsPC
    obtain ⟨j,within,eq⟩ := existsPC
    apply child_before_wrapper entry .copy next
    rw [eq]
    exact offset_in codeValid within
  · rw [setup.destination,show Discv5.Copy.ARM64.size v=src.size from setup.size]
    exact setup.frame.nodeWritable entry fit space
  · rw [setup.source,show Discv5.Copy.ARM64.size v=src.size from setup.size]
    exact setup.input.read
  · intro a instruction output
    have codeCell : (childCode s .copy).Contains a := by
      rw [setup.pc] at instruction
      obtain ⟨j,within,rfl⟩ := instruction
      exact offset_in codeValid within
    apply entry.portableSeparate (tableLoan s) (by simp) (childCode s .copy) (by simp [codeRegions]) a _ codeCell
    apply selected_table entry fit
    apply within_piece (selectedRegion s i) (slot_region entry fit) space
    rwa [setup.destination,show Discv5.Copy.ARM64.size v=src.size from setup.size] at output
  · intro a input output
    apply setup.input.separate a
    · rw [setup.source,show Discv5.Copy.ARM64.size v=src.size from setup.size] at input
      obtain ⟨j,within,rfl⟩ := input
      exact offset_in setup.input.valid within
    · apply within_piece (selectedRegion s i) (slot_region entry fit) space
      rwa [setup.destination,show Discv5.Copy.ARM64.size v=src.size from setup.size] at output
  · unfold Discv5.Copy.ARM64.source Discv5.Copy.ARM64.size
    rw [setup.source,setup.size]
    exact setup.input.valid
  · unfold Discv5.Copy.ARM64.destination Discv5.Copy.ARM64.size
    rw [setup.destination,setup.size]
    exact dstValid
  · rw [link,setup.frame.exec]
    exact (entry.ownImage next).2.1

theorem copy_run_bounded_recorded {s v : State} {i off : Nat} {src : Region} {call next : Site} (entry : Entry s enr)
    (children : CheckedChildren) (fit : i<442) (space : off+src.size≤448) (base : off<448)
    (bound : childAt call = some .copy) (edge : BitVec.ofNat 64 (4*call.val)+4#64 = BitVec.ofNat 64 (4*next.val))
    (setup : CopySetup s v i off src next) :
    ∃ (t : State) (events : List (Observation .copy)),
      Replay s.pc (continuation s) v (events.map (Event.child .copy)) t ∧
      Cursor s next t ∧ t.sp=privateSP s ∧ CommitFrame s i t.mem ∧
      t.mem = v.mem.writeBytes (slotAddress (view s) i+BitVec.ofNat 64 off)
        (Discv5.Copy.ARM64.readBytes v.mem src.base src.size) ∧
      (∀ a, ¬(selectedRegion s i).Contains a → t.mem.cells a=v.mem.cells a) ∧
      (∀ r : BitVec 5, r≠0#5 → r≠1#5 → r≠2#5 → r≠3#5 →
        t.readReg64 (.gpr r)=v.readReg64 (.gpr r)) ∧ events.length ≤ 5 * src.size + 4 ∧
      Discv5.Copy.ARM64.Completed v t events := by
  have ready := copy_entry entry fit space base setup
  have link := setup.link.trans (site_edge s.pc _ _ 4#64 edge).symm
  obtain ⟨t,events,ran,done⟩ := invoke_child (initial:=s) children call bound setup.pc link ready
  have abi := children.copy.abi v t events ready done
  have safety := children.copy.memorySafety v t events ready done
  have stable (a : Address) (outside : ¬(selectedRegion s i).Contains a) :
      t.mem.cells a = v.mem.cells a := by
    apply safety.2.1 a
    intro inside
    apply outside
    apply within_piece (selectedRegion s i) (slot_region entry fit) space
    change Discv5.Copy.ARM64.Within (v.readReg64 .x0) (v.readReg64 .x2).toNat a at inside
    rwa [setup.destination,setup.size] at inside
  have frame := setup.frame.update safety.2.2 (fun a h _ => stable a h)
  obtain ⟨w,actual,returned,kept,mem,output⟩ := Discv5.Copy.ARM64.wholeCall ready.cursor rfl
  obtain ⟨q,trace,_,_,_,limit,unique,_⟩ := children.copy.termination v ready
  have traceBound : events.length ≤ 5 * src.size + 4 := by
    rw [(unique t events done).2]
    simpa [show Discv5.Copy.ARM64.size v = src.size from setup.size] using limit
  have same := (unique t events done).1.trans ((unique w _ ⟨actual,returned,
    (Discv5.Copy.ARM64.kept_status kept).trans setup.live⟩).1).symm
  rw [setup.destination,setup.source,show Discv5.Copy.ARM64.size v=src.size from setup.size] at mem
  refine ⟨t,events,ran,⟨frame.loaded entry fit,done.2.2,abi.1.trans setup.link⟩,
    (congrArg State.sp abi.2).trans setup.sp,frame,(congrArg State.mem same).trans mem,stable,?_,traceBound,done⟩
  intro r other0 other1 other2 other3
  have observed := congrArg (fun x : State => x.regs.read r) abi.2
  simp only [Discv5.Copy.ARM64.kept,RegFile.read,other0,other1,other2,other3,or_self,if_false] at observed
  simp only [State.readReg64,RegFile.read,observed]

/-- Projection retaining the bounded copy-call interface. -/
theorem copy_run_bounded {s v : State} {i off : Nat} {src : Region} {call next : Site} (entry : Entry s enr)
    (children : CheckedChildren) (fit : i<442) (space : off+src.size≤448) (base : off<448)
    (bound : childAt call = some .copy) (edge : BitVec.ofNat 64 (4*call.val)+4#64 = BitVec.ofNat 64 (4*next.val))
    (setup : CopySetup s v i off src next) :
    ∃ (t : State) (events : List (Observation .copy)),
      Replay s.pc (continuation s) v (events.map (Event.child .copy)) t ∧
      Cursor s next t ∧ t.sp=privateSP s ∧ CommitFrame s i t.mem ∧
      t.mem = v.mem.writeBytes (slotAddress (view s) i+BitVec.ofNat 64 off)
        (Discv5.Copy.ARM64.readBytes v.mem src.base src.size) ∧
      (∀ a, ¬(selectedRegion s i).Contains a → t.mem.cells a=v.mem.cells a) ∧
      (∀ r : BitVec 5, r≠0#5 → r≠1#5 → r≠2#5 → r≠3#5 →
        t.readReg64 (.gpr r)=v.readReg64 (.gpr r)) ∧ events.length ≤ 5 * src.size + 4 := by
  obtain ⟨t,events,run,cursor,sp,frame,memory,stable,kept,limit,_⟩ :=
    copy_run_bounded_recorded entry children fit space base bound edge setup
  exact ⟨t,events,run,cursor,sp,frame,memory,stable,kept,limit⟩

theorem copy_run {s v : State} {i off : Nat} {src : Region} {call next : Site} (entry : Entry s enr)
    (children : CheckedChildren) (fit : i<442) (space : off+src.size≤448) (base : off<448)
    (bound : childAt call = some .copy) (edge : BitVec.ofNat 64 (4*call.val)+4#64 = BitVec.ofNat 64 (4*next.val))
    (setup : CopySetup s v i off src next) :
    ∃ (t : State) (events : List (Observation .copy)),
      Replay s.pc (continuation s) v (events.map (Event.child .copy)) t ∧
      Cursor s next t ∧ t.sp=privateSP s ∧ CommitFrame s i t.mem ∧
      t.mem = v.mem.writeBytes (slotAddress (view s) i+BitVec.ofNat 64 off)
        (Discv5.Copy.ARM64.readBytes v.mem src.base src.size) ∧
      (∀ a, ¬(selectedRegion s i).Contains a → t.mem.cells a=v.mem.cells a) ∧
      (∀ r : BitVec 5, r≠0#5 → r≠1#5 → r≠2#5 → r≠3#5 →
        t.readReg64 (.gpr r)=v.readReg64 (.gpr r)) := by
  obtain ⟨t,events,run,here,sp,frame,memory,stable,kept,_⟩ :=
    copy_run_bounded entry children fit space base bound edge setup
  exact ⟨t,events,run,here,sp,frame,memory,stable,kept⟩

end Discv5.NodeAdd.ARM64
