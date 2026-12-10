import Proofs.Discv5NodeAddARM64Copy
import Proofs.Discv5NodeAddARM64Store

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in)
open Discv5.EntrySet.ARM64 (piece)
open Discv5.Model.NodeCount.ARM64 (writeAt)

set_option maxHeartbeats 2300000
set_option maxRecDepth 9500

structure CopyPhase (s t : State) (site : Site) (i : Nat) : Prop where
  cursor : Cursor s site t
  sp : t.sp=privateSP s
  frame : CommitFrame s i t.mem
  saved : SavedFrame s t.mem
  endpoint : Discv5.ENREndpoint.ARM64.readEndpoint t.mem (endpointBase s) = expectedEndpoint s
  endpointRead : t.mem.canRead (endpointBase s) 32 = true
  remote : t.readReg64 (.gpr 19) = enrBase s
  record : t.readReg64 (.gpr 20) = recordBase s
  chosen : t.readReg64 (.gpr 21) = slotAddress (view s) i

theorem known_commit {s u : State} {i : Nat} (phase : KnownFitsPhase s u i)
    (allowed : knownPermitted s i = true) : CopyPhase s u 83 i := by
  have at83 := phase.cursor
  change Cursor s (if knownPermitted s i then 83 else 104) u at at83
  rw [if_pos allowed] at at83
  exact ⟨at83,phase.sp,phase.frame.commit,phase.saved,phase.endpoint,phase.endpointRead,
    phase.remote,phase.record,phase.selection⟩

theorem slot_write_keeps_upper {s : State} (entry : Entry s enr) {i : Nat} (fit : i<442)
    {before after : Memory}
    (stable : ∀ a, ¬(selectedRegion s i).Contains a → after.cells a = before.cells a) :
    ∀ a, (stack s).Contains a → after.cells a = before.cells a := by
  intro a inside
  apply stable
  intro selected
  exact entry.stackSeparate (tableLoan s) (by simp [readRegions]) (table_not_stack s) a
    inside (selected_table entry fit selected)

theorem saved_after_commit {s : State} {i : Nat} {before after : Memory} (entry : Entry s enr)
    (frame : CommitFrame s i after) (fit : i<442) (saved : SavedFrame s before)
    (same : ∀ a, (stack s).Contains a → after.cells a=before.cells a) : SavedFrame s after := by
  have stable (k j : Nat) (kf : k<12) (jf : j<8) :
      after.cells (Discv5.Bucket.ARM64.slot (privateSP s) k+BitVec.ofNat 64 j) =
        before.cells (Discv5.Bucket.ARM64.slot (privateSP s) k+BitVec.ofNat 64 j) := by
    apply same
    unfold Discv5.Bucket.ARM64.slot
    rw [local_base,BitVec.add_assoc,BitVec.add_assoc,show 96#64=BitVec.ofNat 64 96 from rfl,
      ← BitVec.ofNat_add,← BitVec.ofNat_add]
    exact offset_in (stack_valid entry) (by change 96+(8*k+j)<224; omega)
  exact ⟨frame.loaded entry fit,
    fun k kf => (Discv5.ENREndpoint.ARM64.read64_same _ (stable k · kf ·)).trans (saved.words k kf),
    fun k kf => (Discv5.ENREndpoint.ARM64.canRead_same _ _ (stable k · kf ·)).trans (saved.grants k kf)⟩

theorem endpoint_cells_agree {s : State} (entry : Entry s enr) {before after : Memory}
    (same : ∀ a, (stack s).Contains a → after.cells a=before.cells a) :
    (∀ j<32, after.cells (endpointBase s+BitVec.ofNat 64 j) =
      before.cells (endpointBase s+BitVec.ofNat 64 j)) := by
  intro j fit
  exact same _ (endpoint_in_stack entry (offset_in (endpoint_spill_valid entry) fit))

theorem endpoint_readback {s : State} {m n : Memory}
    (data : ∀ j<32, m.cells (endpointBase s+BitVec.ofNat 64 j) = n.cells (endpointBase s+BitVec.ofNat 64 j)) :
    Discv5.ENREndpoint.ARM64.readEndpoint m (endpointBase s) =
      Discv5.ENREndpoint.ARM64.readEndpoint n (endpointBase s) := by
  have word (off : Nat) (fit : off+8≤32) :
      m.read64 (endpointBase s+BitVec.ofNat 64 off)=n.read64 (endpointBase s+BitVec.ofNat 64 off) := by
    apply Discv5.ENREndpoint.ARM64.read64_same
    intro j within
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact data _ (by omega)
  unfold Discv5.ENREndpoint.ARM64.readEndpoint
  rw [show endpointBase s = endpointBase s+BitVec.ofNat 64 0 by simp,word 0 (by decide)]
  simp only [BitVec.add_zero]
  rw [word 8 (by decide),word 16 (by decide),word 24 (by decide)]

theorem advance_copy_bounded_recorded {s u v : State} {i off : Nat} {src : Region} {start call next : Site}
    (entry : Entry s enr) (children : CheckedChildren) (phase : CopyPhase s u start i)
    (fit : i<442) (space : off+src.size≤448) (base : off<448)
    (bound : childAt call = some .copy)
    (edge : BitVec.ofNat 64 (4*call.val)+4#64 = BitVec.ofNat 64 (4*next.val))
    (setup : CopySetup s v i off src next)
    (args : v.mem=u.mem ∧ v.readReg64 (.gpr 19)=enrBase s ∧
      v.readReg64 (.gpr 20)=recordBase s ∧ v.readReg64 (.gpr 21)=slotAddress (view s) i) :
    ∃ (t : State) (events : List (Observation .copy)),
      Replay s.pc (continuation s) v (events.map (Event.child .copy)) t ∧
      CopyPhase s t next i ∧
      t.mem = u.mem.writeBytes (slotAddress (view s) i+BitVec.ofNat 64 off)
        (Discv5.Copy.ARM64.readBytes u.mem src.base src.size) ∧ events.length ≤ 5 * src.size + 4 ∧
      Discv5.Copy.ARM64.Completed v t events := by
  obtain ⟨t,events,ran,cursor,sp,frame,mem,stable,keep,limit,done⟩ :=
    copy_run_bounded_recorded entry children fit space base bound edge setup
  have stackStable (a : Address) (inside : (stack s).Contains a) : t.mem.cells a=u.mem.cells a :=
    (slot_write_keeps_upper entry fit stable a inside).trans (congrArg (fun x : Memory => x.cells a) args.1)
  have epCells := endpoint_cells_agree entry stackStable
  refine ⟨t,events,ran,⟨cursor,sp,frame,saved_after_commit entry frame fit phase.saved stackStable,
    (endpoint_readback epCells).trans phase.endpoint,
    (Discv5.ENREndpoint.ARM64.canRead_same _ _ epCells).trans phase.endpointRead,?_,?_,?_⟩,?_,limit,done⟩
  · exact (keep 19 (by decide) (by decide) (by decide) (by decide)).trans args.2.1
  · exact (keep 20 (by decide) (by decide) (by decide) (by decide)).trans args.2.2.1
  · exact (keep 21 (by decide) (by decide) (by decide) (by decide)).trans args.2.2.2
  · rwa [args.1] at mem

/-- Projection retaining the bounded copy-stage interface. -/
theorem advance_copy_bounded {s u v : State} {i off : Nat} {src : Region} {start call next : Site}
    (entry : Entry s enr) (children : CheckedChildren) (phase : CopyPhase s u start i)
    (fit : i<442) (space : off+src.size≤448) (base : off<448)
    (bound : childAt call = some .copy)
    (edge : BitVec.ofNat 64 (4*call.val)+4#64 = BitVec.ofNat 64 (4*next.val))
    (setup : CopySetup s v i off src next)
    (args : v.mem=u.mem ∧ v.readReg64 (.gpr 19)=enrBase s ∧
      v.readReg64 (.gpr 20)=recordBase s ∧ v.readReg64 (.gpr 21)=slotAddress (view s) i) :
    ∃ (t : State) (events : List (Observation .copy)),
      Replay s.pc (continuation s) v (events.map (Event.child .copy)) t ∧
      CopyPhase s t next i ∧
      t.mem = u.mem.writeBytes (slotAddress (view s) i+BitVec.ofNat 64 off)
        (Discv5.Copy.ARM64.readBytes u.mem src.base src.size) ∧ events.length ≤ 5 * src.size + 4 := by
  obtain ⟨t,events,run,phase,memory,limit,_⟩ :=
    advance_copy_bounded_recorded entry children phase fit space base bound edge setup args
  exact ⟨t,events,run,phase,memory,limit⟩

theorem advance_copy {s u v : State} {i off : Nat} {src : Region} {start call next : Site}
    (entry : Entry s enr) (children : CheckedChildren) (phase : CopyPhase s u start i)
    (fit : i<442) (space : off+src.size≤448) (base : off<448)
    (bound : childAt call = some .copy)
    (edge : BitVec.ofNat 64 (4*call.val)+4#64 = BitVec.ofNat 64 (4*next.val))
    (setup : CopySetup s v i off src next)
    (args : v.mem=u.mem ∧ v.readReg64 (.gpr 19)=enrBase s ∧
      v.readReg64 (.gpr 20)=recordBase s ∧ v.readReg64 (.gpr 21)=slotAddress (view s) i) :
    ∃ (t : State) (events : List (Observation .copy)),
      Replay s.pc (continuation s) v (events.map (Event.child .copy)) t ∧
      CopyPhase s t next i ∧
      t.mem = u.mem.writeBytes (slotAddress (view s) i+BitVec.ofNat 64 off)
        (Discv5.Copy.ARM64.readBytes u.mem src.base src.size) := by
  obtain ⟨t,events,run,phase,memory,_⟩ := advance_copy_bounded entry children phase fit space base bound edge setup args
  exact ⟨t,events,run,phase,memory⟩

/-- Actual wrapper and checked copy segments in the record commit suffix. -/
inductive CommitEvents (s : State) : List Event → Prop where
  | marked (sites : List Site) : CommitEvents s (sites.map (marked s))
  | copy {v t : State} {i off : Nat} {src : Region} {next : Site}
      {trace : List (Observation .copy)} (fit : i<442) (space : off+src.size≤448) (base : off<448)
      (setup : CopySetup s v i off src next)
      (actual : src = piece (enrInput s) 0 32 ∨ src = piece (enrInput s) 32 33 ∨
        src = endpointSpill s ∨ src = recordPayload s)
      (done : Discv5.Copy.ARM64.Completed v t trace) : CommitEvents s (trace.map (Event.child .copy))
  | readEnr (site : Site) (off : Nat) (fit : off+8≤128) :
      CommitEvents s [.caller ⟨sitePC s.pc site,some (enrBase s+BitVec.ofNat 64 off,8),none⟩]
  | readRecord (site : Site) (off : Nat) (fit : off+8≤24) :
      CommitEvents s [.caller ⟨sitePC s.pc site,some (recordBase s+BitVec.ofNat 64 off,8),none⟩]
  | writeSlot (site : Site) (i off : Nat) (fit : i<442) (space : off+8≤448) :
      CommitEvents s [.caller ⟨sitePC s.pc site,none,some (slotAddress (view s) i+BitVec.ofNat 64 off,8)⟩]
  | zero {u t : State} {bucket : Address} {i : Nat} {trace : List (Observation .zero)}
      (phase : Selected s u bucket) (chosen : chosenSlot s bucket = some i)
      (done : Discv5.Zero.ARM64.Completed (zeroLinked s u i) t trace) :
      CommitEvents s (trace.map (Event.child .zero))
  | readScratch (site : Site) (off : Nat) (fit : off+8≤32) :
      CommitEvents s [.caller ⟨sitePC s.pc site,some (scratchBase s+BitVec.ofNat 64 off,8),none⟩]
  | readState (site : Site) (off : Nat) (fit : off+8≤2096) :
      CommitEvents s [.caller ⟨sitePC s.pc site,some (stateBase s+BitVec.ofNat 64 off,8),none⟩]
  | writeRefresh (site : Site) :
      CommitEvents s [.caller ⟨sitePC s.pc site,none,some (stateBase s+168#64,8)⟩]
  | writeSlotByte (site : Site) (i off : Nat) (fit : i<442) (space : off+1≤448) :
      CommitEvents s [.caller ⟨sitePC s.pc site,none,some (slotAddress (view s) i+BitVec.ofNat 64 off,1)⟩]
  | finish : CommitEvents s (finishTrace s)
  | append {left right : List Event} : CommitEvents s left → CommitEvents s right → CommitEvents s (left++right)

theorem copy_identifier_bounded_recorded {s u : State} {i : Nat} (entry : Entry s enr) (children : CheckedChildren)
    (fit : i<442) (phase : CopyPhase s u 83 i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CopyPhase s t 87 i ∧
      t.mem = u.mem.writeBytes (slotAddress (view s) i) (Discv5.Copy.ARM64.readBytes u.mem (enrBase s) 32) ∧ CommitEvents s events ∧ events.length ≤ 168 := by
  obtain ⟨dest,at84⟩ := phase.cursor.move (j:=84) entry 0 21 (by decide) rfl (by decide)
  rw [phase.chosen] at dest at84
  let a := writeAt u 0 (slotAddress (view s) i) (sitePC s.pc 84)
  have next : Cursor s 84 a := at84
  obtain ⟨src,at85⟩ := next.move (j:=85) entry 1 19 (by decide) rfl (by decide)
  have source : a.readReg64 (.gpr 19)=enrBase s := rfl.trans phase.remote
  rw [source] at src at85
  obtain ⟨len,at86⟩ := at85.literal (j:=86) entry 2 32 (by decide) rfl (by decide)
  let b := writeAt a 1 (enrBase s) (sitePC s.pc 85)
  let c := writeAt b 2 32#64 (sitePC s.pc 86)
  let v := linked s c 86 (childPC s.pc .copy)
  have target := (call_destination s.pc (i:=86) (callee:=.copy) (delta:=-9112#64) (by decide)).2.2
  have invoke := at86.link entry (-9112#64) _ rfl target
  have loan : CopyLoan s i v.mem (piece (enrInput s) 0 32) :=
    phase.frame.copyInput entry fit (by simp [readRegions]) (enr_not_stack s)
      (by simp) (by change 32≤128; decide) (by change 0<128; decide)
  have ready : CopySetup s v i 0 (piece (enrInput s) 0 32) 87 :=
    ⟨rfl,site_edge _ 86 87 4#64 (by decide),phase.sp,phase.cursor.running,
      (BitVec.add_zero _).symm,by change enrBase s=enrBase s+0#64; rw [BitVec.add_zero],rfl,phase.frame,loan⟩
  obtain ⟨t,events,copy,next,mem,cap,done⟩ := advance_copy_bounded_recorded (call:=86) entry children phase fit
    (by change 0+32≤448; decide) (by decide) rfl (by decide) ready
    ⟨rfl,rfl.trans phase.remote,rfl.trans phase.record,rfl.trans phase.chosen⟩
  have loaned : CommitEvents s ([83,84,85,86].map (marked s) ++ events.map (Event.child .copy)) :=
    .append (.marked _) (.copy fit (by change 0+32≤448; decide) (by decide) ready (Or.inl rfl) done)
  refine ⟨t,_,dest.append (src.append (len.append (invoke.append copy))),next,?_,loaned,?_⟩
  · change t.mem = u.mem.writeBytes _ _ at mem
    simpa only [piece,enrInput,BitVec.add_zero] using mem
  · change events.length ≤ 164 at cap
    simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]
    omega

/-- Projection retaining the bounded copy-piece interface. -/
theorem copy_identifier_bounded {s u : State} {i : Nat} (entry : Entry s enr) (children : CheckedChildren)
    (fit : i<442) (phase : CopyPhase s u 83 i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CopyPhase s t 87 i ∧
      t.mem = u.mem.writeBytes (slotAddress (view s) i) (Discv5.Copy.ARM64.readBytes u.mem (enrBase s) 32) ∧ events.length ≤ 168 := by
  obtain ⟨t,events,run,phase,memory,_,bound⟩ := copy_identifier_bounded_recorded entry children fit phase
  exact ⟨t,events,run,phase,memory,bound⟩

theorem copy_identifier {s u : State} {i : Nat} (entry : Entry s enr) (children : CheckedChildren)
    (fit : i<442) (phase : CopyPhase s u 83 i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CopyPhase s t 87 i ∧
      t.mem = u.mem.writeBytes (slotAddress (view s) i) (Discv5.Copy.ARM64.readBytes u.mem (enrBase s) 32) := by
  obtain ⟨t,events,run,phase,memory,_⟩ := copy_identifier_bounded entry children fit phase
  exact ⟨t,events,run,phase,memory⟩

theorem copy_public_key_bounded_recorded {s u : State} {i : Nat} (entry : Entry s enr) (children : CheckedChildren)
    (fit : i<442) (phase : CopyPhase s u 87 i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CopyPhase s t 91 i ∧
      t.mem = u.mem.writeBytes (slotAddress (view s) i+32#64)
        (Discv5.Copy.ARM64.readBytes u.mem (enrBase s+32#64) 33) ∧ CommitEvents s events ∧ events.length ≤ 173 := by
  obtain ⟨dest,at88⟩ := phase.cursor.add (j:=88) entry 0 (.gpr 21) 32 rfl (by decide)
  rw [phase.chosen] at dest at88
  let a := writeAt u 0 (slotAddress (view s) i+32#64) (sitePC s.pc 88)
  have next : Cursor s 88 a := at88
  obtain ⟨src,at89⟩ := next.add (j:=89) entry 1 (.gpr 19) 32 rfl (by decide)
  have source : a.readReg64 (.gpr 19)=enrBase s := rfl.trans phase.remote
  rw [source] at src at89
  obtain ⟨len,at90⟩ := at89.literal (j:=90) entry 2 33 (by decide) rfl (by decide)
  let b := writeAt a 1 (enrBase s+32#64) (sitePC s.pc 89)
  let c := writeAt b 2 33#64 (sitePC s.pc 90)
  let v := linked s c 90 (childPC s.pc .copy)
  have target := (call_destination s.pc (i:=90) (callee:=.copy) (delta:=-9128#64) (by decide)).2.2
  have invoke := at90.link entry (-9128#64) _ rfl target
  have loan : CopyLoan s i v.mem (piece (enrInput s) 32 33) :=
    phase.frame.copyInput entry fit (by simp [readRegions]) (enr_not_stack s)
      (by simp) (by change 32+33≤128; decide) (by change 32<128; decide)
  have ready : CopySetup s v i 32 (piece (enrInput s) 32 33) 91 :=
    ⟨rfl,site_edge _ 90 91 4#64 (by decide),phase.sp,phase.cursor.running,rfl,rfl,rfl,phase.frame,loan⟩
  obtain ⟨t,events,copy,next,mem,cap,done⟩ := advance_copy_bounded_recorded (call:=90) entry children phase fit
    (by change 32+33≤448; decide) (by decide) rfl (by decide) ready
    ⟨rfl,rfl.trans phase.remote,rfl.trans phase.record,rfl.trans phase.chosen⟩
  have loaned : CommitEvents s ([87,88,89,90].map (marked s) ++ events.map (Event.child .copy)) :=
    .append (.marked _) (.copy fit (by change 32+33≤448; decide) (by decide) ready (Or.inr (Or.inl rfl)) done)
  refine ⟨t,_,dest.append (src.append (len.append (invoke.append copy))),next,mem,loaned,?_⟩
  change events.length ≤ 169 at cap
  simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]
  omega

/-- Projection retaining the bounded copy-piece interface. -/
theorem copy_public_key_bounded {s u : State} {i : Nat} (entry : Entry s enr) (children : CheckedChildren)
    (fit : i<442) (phase : CopyPhase s u 87 i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CopyPhase s t 91 i ∧
      t.mem = u.mem.writeBytes (slotAddress (view s) i+32#64)
        (Discv5.Copy.ARM64.readBytes u.mem (enrBase s+32#64) 33) ∧ events.length ≤ 173 := by
  obtain ⟨t,events,run,phase,memory,_,bound⟩ := copy_public_key_bounded_recorded entry children fit phase
  exact ⟨t,events,run,phase,memory,bound⟩

theorem copy_public_key {s u : State} {i : Nat} (entry : Entry s enr) (children : CheckedChildren)
    (fit : i<442) (phase : CopyPhase s u 87 i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CopyPhase s t 91 i ∧
      t.mem = u.mem.writeBytes (slotAddress (view s) i+32#64)
        (Discv5.Copy.ARM64.readBytes u.mem (enrBase s+32#64) 33) := by
  obtain ⟨t,events,run,phase,memory,_⟩ := copy_public_key_bounded entry children fit phase
  exact ⟨t,events,run,phase,memory⟩

theorem copy_endpoint_bounded_recorded {s u : State} {i : Nat} (entry : Entry s enr) (children : CheckedChildren)
    (fit : i<442) (phase : CopyPhase s u 91 i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CopyPhase s t 95 i ∧
      t.mem = u.mem.writeBytes (slotAddress (view s) i+72#64)
        (Discv5.Copy.ARM64.readBytes u.mem (endpointBase s) 32) ∧ CommitEvents s events ∧ events.length ≤ 168 := by
  obtain ⟨dest,at92⟩ := phase.cursor.add (j:=92) entry 0 (.gpr 21) 72 rfl (by decide)
  rw [phase.chosen] at dest at92
  let a := writeAt u 0 (slotAddress (view s) i+72#64) (sitePC s.pc 92)
  have next : Cursor s 92 a := at92
  obtain ⟨src,at93⟩ := next.add (j:=93) entry 1 .sp 96 rfl (by decide)
  have source : a.readReg64 .sp+(96 : BitVec 12).zeroExtend 64=endpointBase s := by
    change u.sp+96#64=privateSP s+96#64
    rw [phase.sp]
  rw [source] at src at93
  obtain ⟨len,at94⟩ := at93.literal (j:=94) entry 2 32 (by decide) rfl (by decide)
  let b := writeAt a 1 (endpointBase s) (sitePC s.pc 93)
  let c := writeAt b 2 32#64 (sitePC s.pc 94)
  let v := linked s c 94 (childPC s.pc .copy)
  have target := (call_destination s.pc (i:=94) (callee:=.copy) (delta:=-9144#64) (by decide)).2.2
  have invoke := at94.link entry (-9144#64) _ rfl target
  have loan : CopyLoan s i v.mem (endpointSpill s) := copy_spill entry fit phase.endpointRead
  have ready : CopySetup s v i 72 (endpointSpill s) 95 :=
    ⟨rfl,site_edge _ 94 95 4#64 (by decide),phase.sp,phase.cursor.running,rfl,rfl,rfl,phase.frame,loan⟩
  obtain ⟨t,events,copy,next,mem,cap,done⟩ := advance_copy_bounded_recorded (call:=94) entry children phase fit
    (by change 72+32≤448; decide) (by decide) rfl (by decide) ready
    ⟨rfl,rfl.trans phase.remote,rfl.trans phase.record,rfl.trans phase.chosen⟩
  have loaned : CommitEvents s ([91,92,93,94].map (marked s) ++ events.map (Event.child .copy)) :=
    .append (.marked _) (.copy fit (by change 72+32≤448; decide) (by decide) ready (Or.inr (Or.inr (Or.inl rfl))) done)
  refine ⟨t,_,dest.append (src.append (len.append (invoke.append copy))),next,mem,loaned,?_⟩
  change events.length ≤ 164 at cap
  simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]
  omega

/-- Projection retaining the bounded copy-piece interface. -/
theorem copy_endpoint_bounded {s u : State} {i : Nat} (entry : Entry s enr) (children : CheckedChildren)
    (fit : i<442) (phase : CopyPhase s u 91 i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CopyPhase s t 95 i ∧
      t.mem = u.mem.writeBytes (slotAddress (view s) i+72#64)
        (Discv5.Copy.ARM64.readBytes u.mem (endpointBase s) 32) ∧ events.length ≤ 168 := by
  obtain ⟨t,events,run,phase,memory,_,bound⟩ := copy_endpoint_bounded_recorded entry children fit phase
  exact ⟨t,events,run,phase,memory,bound⟩

theorem copy_endpoint {s u : State} {i : Nat} (entry : Entry s enr) (children : CheckedChildren)
    (fit : i<442) (phase : CopyPhase s u 91 i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CopyPhase s t 95 i ∧
      t.mem = u.mem.writeBytes (slotAddress (view s) i+72#64)
        (Discv5.Copy.ARM64.readBytes u.mem (endpointBase s) 32) := by
  obtain ⟨t,events,run,phase,memory,_⟩ := copy_endpoint_bounded entry children fit phase
  exact ⟨t,events,run,phase,memory⟩

end Discv5.NodeAdd.ARM64
