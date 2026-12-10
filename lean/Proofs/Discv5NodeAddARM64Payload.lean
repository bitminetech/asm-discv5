import Proofs.Discv5NodeAddARM64CopyStages
import Proofs.Discv5MsgFieldARM64Step

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (write64_bytes wordBytes)
open Discv5.EntrySet.ARM64 (piece)
open Discv5.Model.NodeCount.ARM64 (writeAt write_same)

set_option maxHeartbeats 2700000
set_option maxRecDepth 10000

theorem CopyPhase.afterWord {s u : State} {i off : Nat} {site next : Site}
    (entry : Entry s enr) (fit : i<442) (space : off+8≤448) (phase : CopyPhase s u site i)
    (value : Address)
    (cursor : Cursor s next (patchedPC u
      (u.mem.write64 (slotAddress (view s) i+BitVec.ofNat 64 off) value) (sitePC s.pc next))) :
    CopyPhase s (patchedPC u (u.mem.write64 (slotAddress (view s) i+BitVec.ofNat 64 off) value)
      (sitePC s.pc next)) next i := by
  let m := u.mem.write64 (slotAddress (view s) i+BitVec.ofNat 64 off) value
  have frame := phase.frame.nodeWord entry fit space value
  have stable (a : Address) (away : ¬(selectedRegion s i).Contains a) : m.cells a=u.mem.cells a := by
    unfold m
    rw [write64_bytes]
    apply Discv5.Copy.ARM64.writeBytes_outside
    intro span
    apply away
    exact Discv5.EntrySet.ARM64.within_piece (selectedRegion s i) (slot_region entry fit)
      (by change off+(wordBytes value).length≤448; simpa [wordBytes] using space) span
  have stackStable := slot_write_keeps_upper entry fit stable
  have same := endpoint_cells_agree entry stackStable
  exact ⟨cursor,phase.sp,frame,saved_after_commit entry frame fit phase.saved stackStable,
    (endpoint_readback same).trans phase.endpoint,
    (Discv5.ENREndpoint.ARM64.canRead_same _ _ same).trans phase.endpointRead,
    phase.remote,phase.record,phase.chosen⟩

theorem store_record_sequence_bounded_recorded {s u : State} {i : Nat} (entry : Entry s enr)
    (fit : i<442) (phase : CopyPhase s u 95 i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CopyPhase s t 97 i ∧
      t.mem = u.mem.write64 (slotAddress (view s) i+112#64) (incomingSequence enr) ∧ CommitEvents s events ∧ events.length ≤ 2 := by
  have readable : u.mem.canRead (u.readReg64 (.gpr 19)+72#64) 8 = true := by
    rw [phase.remote]
    exact phase.frame.loanRead entry fit (r:=enrInput s) (by simp [readRegions]) (enr_not_stack s)
      (by simp) 72 8 (by change 72+8≤128; decide)
  obtain ⟨read,at96⟩ := phase.cursor.load (j:=96) entry 9 19 72#64 (by decide) readable rfl (by decide)
  have value : u.mem.read64 (enrBase s+72#64) = incomingSequence enr :=
    (phase.frame.loanWord entry fit (r:=enrInput s) (by simp [readRegions]) (enr_not_stack s)
      (by simp) (off:=72) (by change 72+8≤128; decide)).trans entry.sequence
  rw [phase.remote,value] at read at96
  let v := writeAt u 9 (incomingSequence enr) (sitePC s.pc 96)
  have here : Cursor s 96 v := at96
  have selected : v.readReg64 (.gpr 21)=slotAddress (view s) i := rfl.trans phase.chosen
  have new : v.readReg64 (.gpr 9)=incomingSequence enr := write_same _ _ _ _ (by decide)
  have admitted : v.mem.canWrite (v.readReg64 (.gpr 21)+112#64) 8 = true := by
    rw [selected]
    exact phase.frame.nodeWritable entry fit (off:=112) (by decide)
  have loaded : ImageLoaded s.pc (v.mem.write64 (v.readReg64 (.gpr 21)+112#64) (v.readReg64 (.gpr 9))) := by
    rw [selected,new]
    exact (phase.frame.nodeWord entry fit (off:=112) (by decide) (incomingSequence enr)).loaded entry fit
  obtain ⟨write,at97⟩ := here.storeWord (j:=97) entry 9 21 112#64 admitted rfl (by decide) loaded
  rw [selected,new] at write at97
  have stage : CopyPhase s v 96 i :=
    ⟨here,phase.sp,phase.frame,phase.saved,phase.endpoint,phase.endpointRead,phase.remote,phase.record,phase.chosen⟩
  exact ⟨_,_,read.append write,stage.afterWord entry fit (off:=112) (by decide) _ at97,rfl,(.append (.readEnr 95 72 (by decide)) (.writeSlot 96 i 112 fit (by decide))),by simp⟩

/-- Projection retaining the bounded store-stage interface. -/
theorem store_record_sequence_bounded {s u : State} {i : Nat} (entry : Entry s enr)
    (fit : i<442) (phase : CopyPhase s u 95 i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CopyPhase s t 97 i ∧
      t.mem = u.mem.write64 (slotAddress (view s) i+112#64) (incomingSequence enr) ∧ events.length ≤ 2 := by
  obtain ⟨t,events,run,phase,memory,_,bound⟩ := store_record_sequence_bounded_recorded entry fit phase
  exact ⟨t,events,run,phase,memory,bound⟩

theorem store_record_sequence {s u : State} {i : Nat} (entry : Entry s enr)
    (fit : i<442) (phase : CopyPhase s u 95 i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CopyPhase s t 97 i ∧
      t.mem = u.mem.write64 (slotAddress (view s) i+112#64) (incomingSequence enr) := by
  obtain ⟨t,events,run,phase,memory,_⟩ := store_record_sequence_bounded entry fit phase
  exact ⟨t,events,run,phase,memory⟩

def recordLengthWord (s : State) : Address := s.mem.read64 (recordBase s+16#64)

structure PayloadPhase (s t : State) (i : Nat) : Prop where
  ready : CopyPhase s t 99 i
  length : t.readReg64 .x2 = recordLengthWord s

theorem store_record_length_bounded_recorded {s u : State} {i : Nat} (entry : Entry s enr)
    (fit : i<442) (phase : CopyPhase s u 97 i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ PayloadPhase s t i ∧
      t.mem = u.mem.write64 (slotAddress (view s) i+136#64) (recordLengthWord s) ∧ CommitEvents s events ∧ events.length ≤ 2 := by
  have readable : u.mem.canRead (u.readReg64 (.gpr 20)+16#64) 8 = true := by
    rw [phase.record]
    exact phase.frame.loanRead entry fit (r:=recordHeader s) (by simp [readRegions]) (header_not_stack s)
      (by simp) 16 8 (by change 16+8≤24; decide)
  obtain ⟨read,at98⟩ := phase.cursor.load (j:=98) entry 2 20 16#64 (by decide) readable rfl (by decide)
  have value : u.mem.read64 (recordBase s+16#64) = recordLengthWord s :=
    phase.frame.loanWord entry fit (r:=recordHeader s) (by simp [readRegions]) (header_not_stack s)
      (by simp) (off:=16) (by change 16+8≤24; decide)
  rw [phase.record,value] at read at98
  let v := writeAt u 2 (recordLengthWord s) (sitePC s.pc 98)
  have here : Cursor s 98 v := at98
  have selected : v.readReg64 (.gpr 21)=slotAddress (view s) i := rfl.trans phase.chosen
  have new : v.readReg64 (.gpr 2)=recordLengthWord s := write_same _ _ _ _ (by decide)
  have admitted : v.mem.canWrite (v.readReg64 (.gpr 21)+136#64) 8 = true := by
    rw [selected]
    exact phase.frame.nodeWritable entry fit (off:=136) (by decide)
  have loaded : ImageLoaded s.pc (v.mem.write64 (v.readReg64 (.gpr 21)+136#64) (v.readReg64 (.gpr 2))) := by
    rw [selected,new]
    exact (phase.frame.nodeWord entry fit (off:=136) (by decide) (recordLengthWord s)).loaded entry fit
  obtain ⟨write,at99⟩ := here.storeWord (j:=99) entry 2 21 136#64 admitted rfl (by decide) loaded
  rw [selected,new] at write at99
  have stage : CopyPhase s v 98 i :=
    ⟨here,phase.sp,phase.frame,phase.saved,phase.endpoint,phase.endpointRead,phase.remote,phase.record,phase.chosen⟩
  exact ⟨_,_,read.append write,⟨stage.afterWord entry fit (off:=136) (by decide) _ at99,new⟩,rfl,(.append (.readRecord 97 16 (by decide)) (.writeSlot 98 i 136 fit (by decide))),by simp⟩

/-- Projection retaining the bounded store-stage interface. -/
theorem store_record_length_bounded {s u : State} {i : Nat} (entry : Entry s enr)
    (fit : i<442) (phase : CopyPhase s u 97 i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ PayloadPhase s t i ∧
      t.mem = u.mem.write64 (slotAddress (view s) i+136#64) (recordLengthWord s) ∧ events.length ≤ 2 := by
  obtain ⟨t,events,run,phase,memory,_,bound⟩ := store_record_length_bounded_recorded entry fit phase
  exact ⟨t,events,run,phase,memory,bound⟩

theorem store_record_length {s u : State} {i : Nat} (entry : Entry s enr)
    (fit : i<442) (phase : CopyPhase s u 97 i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ PayloadPhase s t i ∧
      t.mem = u.mem.write64 (slotAddress (view s) i+136#64) (recordLengthWord s) := by
  obtain ⟨t,events,run,phase,memory,_⟩ := store_record_length_bounded entry fit phase
  exact ⟨t,events,run,phase,memory⟩

theorem copy_payload_prepared_bounded_recorded {s u : State} {i : Nat} (entry : Entry s enr) (children : CheckedChildren)
    (fit : i<442) (phase : PayloadPhase s u i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CopyPhase s t 103 i ∧
      t.mem = u.mem.writeBytes (slotAddress (view s) i+144#64)
        (Discv5.Copy.ARM64.readBytes u.mem (payloadBase s) (recordLength s)) ∧
      ∃ v head tail, events = head++tail ∧ Replay s.pc (continuation s) u head v ∧
        Replay s.pc (continuation s) v tail t ∧ CopySetup s v i 144 (recordPayload s) 103 ∧ CommitEvents s events ∧ events.length ≤ 1508 := by
  have sourceRead : u.mem.canRead (u.readReg64 (.gpr 20)+8#64) 8 = true := by
    rw [phase.ready.record]
    exact phase.ready.frame.loanRead entry fit (r:=recordHeader s) (by simp [readRegions]) (header_not_stack s)
      (by simp) 8 8 (by change 8+8≤24; decide)
  obtain ⟨read,at100⟩ := phase.ready.cursor.load (j:=100) entry 9 20 8#64 (by decide) sourceRead rfl (by decide)
  have value : u.mem.read64 (recordBase s+8#64) = recordOffset s :=
    phase.ready.frame.loanWord entry fit (r:=recordHeader s) (by simp [readRegions]) (header_not_stack s)
      (by simp) (off:=8) (by change 8+8≤24; decide)
  rw [phase.ready.record,value] at read at100
  let a := writeAt u 9 (recordOffset s) (sitePC s.pc 100)
  let b := writeAt a 1 (payloadBase s) (sitePC s.pc 101)
  have first : Cursor s 100 a := at100
  have calculate : (program s.pc).evalInst instructions[(100 : Site).val]! a = b := by
    change execInstWithSvc noSyscalls (Discv5.Model.MsgField.ARM64.addShift 1 20 9 0) a = b
    rw [Discv5.Model.MsgField.ARM64.eval_addShift _ _ _ _ _ (by decide) (by decide),BitVec.shiftLeft_zero]
    have base : a.readReg64 (.gpr 20) = recordBase s := rfl.trans phase.ready.record
    have off : a.readReg64 (.gpr 9) = recordOffset s := write_same _ _ _ _ (by decide)
    rw [base,off,first.pc,site_edge _ 100 101 4#64 (by decide)]
    rfl
  have ⟨added,at101⟩ := first.retire (j:=101) entry calculate rfl rfl rfl
  change Replay s.pc (continuation s) a [.caller ⟨a.pc,none,none⟩] b at added
  rw [first.pc] at added
  obtain ⟨dest,at102⟩ := at101.add (j:=102) entry 0 (.gpr 21) 144 rfl (by decide)
  have chosen : b.readReg64 (.gpr 21)=slotAddress (view s) i := rfl.trans phase.ready.chosen
  rw [chosen] at dest at102
  let c := writeAt b 0 (slotAddress (view s) i+144#64) (sitePC s.pc 102)
  let v := linked s c 102 (childPC s.pc .copy)
  have target := (call_destination s.pc (i:=102) (callee:=.copy) (delta:=-9176#64) (by decide)).2.2
  have invoke := at102.link entry (-9176#64) _ rfl target
  have loan : CopyLoan s i v.mem (recordPayload s) := by
    have basis := phase.ready.frame.copyInput entry fit (r:=recordPayload s) (by simp [readRegions])
      (payload_not_stack entry) (by simp) (off:=0) (len:=recordLength s)
      (by change 0+recordLength s≤recordLength s; omega)
      entry.recordBound.1
    have eq : piece (recordPayload s) 0 (recordLength s) = recordPayload s := by
      unfold piece recordPayload
      rw [BitVec.add_zero]
    rwa [eq] at basis
  have len : (v.readReg64 .x2).toNat = (recordPayload s).size :=
    congrArg BitVec.toNat phase.length
  have ready : CopySetup s v i 144 (recordPayload s) 103 :=
    ⟨rfl,site_edge _ 102 103 4#64 (by decide),phase.ready.sp,phase.ready.cursor.running,rfl,rfl,len,phase.ready.frame,loan⟩
  obtain ⟨t,events,copy,next,mem,cap,done⟩ := advance_copy_bounded_recorded (call:=102) entry children phase.ready fit
    (by change 144+recordLength s≤448; have := entry.recordBound.2; omega) (by decide)
    rfl (by decide) ready
    ⟨rfl,rfl.trans phase.ready.remote,rfl.trans phase.ready.record,rfl.trans phase.ready.chosen⟩
  refine ⟨t,_,read.append (added.append (dest.append (invoke.append copy))),next,mem,
    v,_,_,by simp,read.append (added.append (dest.append invoke)),copy,ready,
    (.append (.readRecord 99 8 (by decide)) (.append (.marked [100]) (.append (.marked [101])
      (.append (.marked [102]) (.copy fit (by change 144+recordLength s≤448; have := entry.recordBound.2; omega)
        (by decide) ready (Or.inr (Or.inr (Or.inr rfl))) done))))),?_⟩
  change events.length ≤ 5 * recordLength s + 4 at cap
  simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]
  have sizeBound := entry.recordBound.2
  omega

/-- Projection retaining the bounded payload-copy interface. -/
theorem copy_payload_prepared_bounded {s u : State} {i : Nat} (entry : Entry s enr) (children : CheckedChildren)
    (fit : i<442) (phase : PayloadPhase s u i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CopyPhase s t 103 i ∧
      t.mem = u.mem.writeBytes (slotAddress (view s) i+144#64)
        (Discv5.Copy.ARM64.readBytes u.mem (payloadBase s) (recordLength s)) ∧
      ∃ v head tail, events = head++tail ∧ Replay s.pc (continuation s) u head v ∧
        Replay s.pc (continuation s) v tail t ∧ CopySetup s v i 144 (recordPayload s) 103 ∧ events.length ≤ 1508 := by
  obtain ⟨t,events,run,next,memory,v,head,tail,split,first,last,setup,_,bound⟩ :=
    copy_payload_prepared_bounded_recorded entry children fit phase
  exact ⟨t,events,run,next,memory,v,head,tail,split,first,last,setup,bound⟩

theorem copy_payload_prepared {s u : State} {i : Nat} (entry : Entry s enr) (children : CheckedChildren)
    (fit : i<442) (phase : PayloadPhase s u i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CopyPhase s t 103 i ∧
      t.mem = u.mem.writeBytes (slotAddress (view s) i+144#64)
        (Discv5.Copy.ARM64.readBytes u.mem (payloadBase s) (recordLength s)) ∧
      ∃ v head tail, events = head++tail ∧ Replay s.pc (continuation s) u head v ∧
        Replay s.pc (continuation s) v tail t ∧ CopySetup s v i 144 (recordPayload s) 103 := by
  obtain ⟨t,events,run,next,memory,v,head,tail,split,first,last,setup,_⟩ :=
    copy_payload_prepared_bounded entry children fit phase
  exact ⟨t,events,run,next,memory,v,head,tail,split,first,last,setup⟩

/-- Projection retaining the original commit-suffix interface. -/
theorem copy_payload {s u : State} {i : Nat} (entry : Entry s enr) (children : CheckedChildren)
    (fit : i<442) (phase : PayloadPhase s u i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CopyPhase s t 103 i ∧
      t.mem = u.mem.writeBytes (slotAddress (view s) i+144#64)
        (Discv5.Copy.ARM64.readBytes u.mem (payloadBase s) (recordLength s)) := by
  obtain ⟨t,events,run,next,memory,_⟩ := copy_payload_prepared entry children fit phase
  exact ⟨t,events,run,next,memory⟩

theorem copy_return_bounded_recorded {s u : State} {i : Nat} (entry : Entry s enr) (phase : CopyPhase s u 103 i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ t.pc=continuation s ∧ t.status=.Running ∧
      t.readReg64 .x0=slotAddress (view s) i ∧ t.mem=u.mem ∧ t.sp=s.sp ∧
      (∀ r : BitVec 5, 19≤r.toNat → r.toNat≤30 → t.readReg64 (.gpr r)=s.readReg64 (.gpr r)) ∧ CommitEvents s events ∧ events.length ≤ 8 := by
  obtain ⟨move,at104⟩ := phase.cursor.move (j:=104) entry 0 21 (by decide) rfl (by decide)
  rw [phase.chosen] at move at104
  let v := writeAt u 0 (slotAddress (view s) i) (sitePC s.pc 104)
  have ready : AfterCursor s 104 v := ⟨at104.pc,at104.running,phase.saved,phase.sp⟩
  obtain ⟨t,tail,pc,sp,live,memory,result,abi,_,_⟩ := finish entry ready
  exact ⟨t,_,move.append tail,pc,live,result.trans (write_same _ 0 _ _ (by decide)),memory,sp,abi,(.append (.marked [103]) .finish),by simp [finishTrace,restoreTrace]⟩

/-- Projection retaining the bounded copy-return interface. -/
theorem copy_return_bounded {s u : State} {i : Nat} (entry : Entry s enr) (phase : CopyPhase s u 103 i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ t.pc=continuation s ∧ t.status=.Running ∧
      t.readReg64 .x0=slotAddress (view s) i ∧ t.mem=u.mem ∧ t.sp=s.sp ∧
      (∀ r : BitVec 5, 19≤r.toNat → r.toNat≤30 → t.readReg64 (.gpr r)=s.readReg64 (.gpr r)) ∧ events.length ≤ 8 := by
  obtain ⟨t,events,run,pc,live,value,memory,sp,abi,_,bound⟩ := copy_return_bounded_recorded entry phase
  exact ⟨t,events,run,pc,live,value,memory,sp,abi,bound⟩

theorem copy_return {s u : State} {i : Nat} (entry : Entry s enr) (phase : CopyPhase s u 103 i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ t.pc=continuation s ∧ t.status=.Running ∧
      t.readReg64 .x0=slotAddress (view s) i ∧ t.mem=u.mem ∧ t.sp=s.sp ∧
      (∀ r : BitVec 5, 19≤r.toNat → r.toNat≤30 → t.readReg64 (.gpr r)=s.readReg64 (.gpr r)) := by
  obtain ⟨t,events,run,pc,live,value,memory,sp,abi,_⟩ := copy_return_bounded entry phase
  exact ⟨t,events,run,pc,live,value,memory,sp,abi⟩

/-- The commit suffix copies the decoded identity, key, and endpoint, stores the
native sequence and extent, then copies the entire canonical encoded record. -/
def writeRecord (s : State) (enr : EthLib.Networking.Enr.Enr) (i : Nat) (m : Memory) : Memory :=
  let a := slotAddress (view s) i
  let withId := m.writeBytes a (Discv5.Copy.ARM64.readBytes m (enrBase s) 32)
  let withKey := withId.writeBytes (a+32#64) (Discv5.Copy.ARM64.readBytes withId (enrBase s+32#64) 33)
  let withEndpoint := withKey.writeBytes (a+72#64) (Discv5.Copy.ARM64.readBytes withKey (endpointBase s) 32)
  let withSequence := withEndpoint.write64 (a+112#64) (incomingSequence enr)
  let withSize := withSequence.write64 (a+136#64) (recordLengthWord s)
  withSize.writeBytes (a+144#64) (Discv5.Copy.ARM64.readBytes withSize (payloadBase s) (recordLength s))

theorem commit_record_prepared_bounded_recorded {s u : State} {i : Nat} (entry : Entry s enr) (children : CheckedChildren)
    (fit : i<442) (phase : CopyPhase s u 83 i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ t.pc=continuation s ∧ t.status=.Running ∧
      t.readReg64 .x0=slotAddress (view s) i ∧ t.mem=writeRecord s enr i u.mem ∧ CommitFrame s i t.mem ∧
      t.sp=s.sp ∧ (∀ r : BitVec 5, 19≤r.toNat → r.toNat≤30 → t.readReg64 (.gpr r)=s.readReg64 (.gpr r)) ∧
      ∃ v head tail, events = head++tail ∧ Replay s.pc (continuation s) u head v ∧
        Replay s.pc (continuation s) v tail t ∧ CopySetup s v i 144 (recordPayload s) 103 ∧ CommitEvents s events ∧ events.length ≤ 2029 := by
  obtain ⟨a,events1,seg1,at87,m1,l1,b1⟩ := copy_identifier_bounded_recorded entry children fit phase
  obtain ⟨b,events2,seg2,at91,m2,l2,b2⟩ := copy_public_key_bounded_recorded entry children fit at87
  obtain ⟨c,events3,seg3,at95,m3,l3,b3⟩ := copy_endpoint_bounded_recorded entry children fit at91
  obtain ⟨d,events4,seg4,at97,m4,l4,b4⟩ := store_record_sequence_bounded_recorded entry fit at95
  obtain ⟨e,events5,seg5,at99,m5,l5,b5⟩ := store_record_length_bounded_recorded entry fit at97
  obtain ⟨f,events6,seg6,at103,m6,v,head,tail,split6,before,after,setup,l6,b6⟩ :=
    copy_payload_prepared_bounded_recorded entry children fit at99
  obtain ⟨t,events7,suffix,pc,live,value,memory,sp,abi,l7,b7⟩ := copy_return_bounded_recorded entry at103
  refine ⟨t,_,seg1.append (seg2.append (seg3.append (seg4.append (seg5.append (seg6.append suffix))))),
    pc,live,value,?_,memory.symm ▸ at103.frame,sp,abi,?new⟩
  · rw [memory,m6,m5,m4,m3,m2,m1]
    rfl
  · refine ⟨v,_,_,?_,seg1.append (seg2.append (seg3.append (seg4.append (seg5.append before)))),
      after.append suffix,setup,.append l1 (.append l2 (.append l3 (.append l4 (.append l5 (.append l6 l7))))),?_⟩
    · simp [split6,List.append_assoc]
    · simp only [List.length_append]
      omega

/-- Projection retaining the bounded commit interface. -/
theorem commit_record_prepared_bounded {s u : State} {i : Nat} (entry : Entry s enr) (children : CheckedChildren)
    (fit : i<442) (phase : CopyPhase s u 83 i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ t.pc=continuation s ∧ t.status=.Running ∧
      t.readReg64 .x0=slotAddress (view s) i ∧ t.mem=writeRecord s enr i u.mem ∧ CommitFrame s i t.mem ∧
      t.sp=s.sp ∧ (∀ r : BitVec 5, 19≤r.toNat → r.toNat≤30 → t.readReg64 (.gpr r)=s.readReg64 (.gpr r)) ∧
      ∃ v head tail, events = head++tail ∧ Replay s.pc (continuation s) u head v ∧
        Replay s.pc (continuation s) v tail t ∧ CopySetup s v i 144 (recordPayload s) 103 ∧ events.length ≤ 2029 := by
  obtain ⟨t,events,run,pc,live,value,memory,frame,sp,abi,v,head,tail,split,first,last,setup,_,bound⟩ :=
    commit_record_prepared_bounded_recorded entry children fit phase
  exact ⟨t,events,run,pc,live,value,memory,frame,sp,abi,v,head,tail,split,first,last,setup,bound⟩

theorem commit_record_prepared {s u : State} {i : Nat} (entry : Entry s enr) (children : CheckedChildren)
    (fit : i<442) (phase : CopyPhase s u 83 i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ t.pc=continuation s ∧ t.status=.Running ∧
      t.readReg64 .x0=slotAddress (view s) i ∧ t.mem=writeRecord s enr i u.mem ∧ CommitFrame s i t.mem ∧
      t.sp=s.sp ∧ (∀ r : BitVec 5, 19≤r.toNat → r.toNat≤30 → t.readReg64 (.gpr r)=s.readReg64 (.gpr r)) ∧
      ∃ v head tail, events = head++tail ∧ Replay s.pc (continuation s) u head v ∧
        Replay s.pc (continuation s) v tail t ∧ CopySetup s v i 144 (recordPayload s) 103 := by
  obtain ⟨t,events,run,pc,live,value,memory,frame,sp,abi,v,head,tail,split,first,last,setup,_⟩ :=
    commit_record_prepared_bounded entry children fit phase
  exact ⟨t,events,run,pc,live,value,memory,frame,sp,abi,v,head,tail,split,first,last,setup⟩

/-- Projection retaining the original commit interface. -/
theorem commit_record {s u : State} {i : Nat} (entry : Entry s enr) (children : CheckedChildren)
    (fit : i<442) (phase : CopyPhase s u 83 i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ t.pc=continuation s ∧ t.status=.Running ∧
      t.readReg64 .x0=slotAddress (view s) i ∧ t.mem=writeRecord s enr i u.mem ∧ CommitFrame s i t.mem ∧
      t.sp=s.sp ∧ (∀ r : BitVec 5, 19≤r.toNat → r.toNat≤30 → t.readReg64 (.gpr r)=s.readReg64 (.gpr r)) := by
  obtain ⟨t,events,run,pc,live,value,memory,frame,sp,abi,_⟩ := commit_record_prepared entry children fit phase
  exact ⟨t,events,run,pc,live,value,memory,frame,sp,abi⟩

end Discv5.NodeAdd.ARM64
