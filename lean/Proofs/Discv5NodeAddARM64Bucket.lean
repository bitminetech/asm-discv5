import Proofs.Discv5NodeAddARM64Route
import Proofs.Discv5BucketARM64ABI
import Equal.Discv5LogDistanceARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_other)
open Discv5.Bucket.ARM64 (offset_in)

set_option maxHeartbeats 1400000

def bucketLinked (initial s : State) : State :=
  let a := writeAt s 0 (stateBase initial) (sitePC initial.pc 41)
  let b := writeAt a 1 (enrBase initial) (sitePC initial.pc 42)
  linked initial b 42 (childPC initial.pc .bucket)

theorem bucket_setup {s u : State} (entry : Entry s enr) (phase : RoutePhase s u enr)
    (new : findIndex s enr = none) :
    Replay s.pc (continuation s) u
      [.caller ⟨sitePC s.pc 40,some (scratchBase s+8#64,8),none⟩,marked s 41,marked s 42]
      (bucketLinked s u) := by
  have cursor := phase.cursor
  rw [if_pos new] at cursor
  have readable : u.mem.canRead (u.readReg64 (.gpr 28)+8#64) 8 = true := by
    rw [phase.header]
    exact phase.frame.loanRead entry (r:=scratch s) (by simp [readRegions]) (scratch_not_stack s)
      8 8 (by change 8+8≤32; decide)
  obtain ⟨load,next⟩ := cursor.load (j:=41) entry 0 28 8 (by decide) readable rfl (by decide)
  rw [phase.header] at load next
  change Replay s.pc (continuation s) u [.caller ⟨sitePC s.pc 40,some (scratchBase s+8#64,8),none⟩]
    (writeAt u 0 (u.mem.read64 (scratchBase s+8#64)) (sitePC s.pc 41)) at load
  change Cursor s 41 (writeAt u 0 (u.mem.read64 (scratchBase s+8#64)) (sitePC s.pc 41)) at next
  rw [phase.frame.statePointer entry] at load next
  obtain ⟨moved,last⟩ := next.move (j:=42) entry 1 19 (by decide) rfl (by decide)
  have ptr : (writeAt u 0 (stateBase s) (sitePC s.pc 41)).readReg64 (.gpr 19) = enrBase s :=
    (write_other _ 0 19 _ _ (by decide)).trans phase.enrPointer
  rw [ptr] at moved last
  have target := (call_destination s.pc (i:=42) (callee:=.bucket) (delta:=-1112#64) (by decide)).2.2
  exact load.append (moved.append (last.link entry (-1112#64) _ rfl target))

theorem StackFrame.textWord {s : State} {m : Memory} (frame : StackFrame s m) (entry : Entry s enr)
    {r : Region} (text : r ∈ codeRegions s) (separate : r ≠ stack s) {i : Nat}
    (fits : i+4≤r.size) :
    m.read32 (r.base+BitVec.ofNat 64 i) = s.mem.read32 (r.base+BitVec.ofNat 64 i) := by
  apply Discv5.Bucket.ARM64.read32_agrees
  intro j fit
  apply frame.outside
  intro writable
  apply entry.stackSeparate r (List.mem_append_right _ text) separate _ writable
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact offset_in (entry.textValid r text) (by omega)

theorem StackFrame.bucketImage {s : State} {m : Memory} (frame : StackFrame s m)
    (entry : Entry s enr) : Discv5.Bucket.ARM64.ImageLoaded (childPC s.pc .bucket) m := by
  intro i
  obtain ⟨aligned,exec,word⟩ := entry.bucketImage i
  refine ⟨aligned,(frame.exec _ _).trans exec,?_⟩
  exact (frame.childWord entry .bucket (by simp [codeRegions])
    (by change 4*i.val+4≤72; have := i.isLt; omega)).trans word

theorem StackFrame.logImage {s : State} {m : Memory} (frame : StackFrame s m)
    (entry : Entry s enr) : Discv5.LogDistance.ARM64.ImageLoaded (logCode s).base m := by
  intro i
  obtain ⟨aligned,exec,word⟩ := entry.logImage i
  refine ⟨aligned,(frame.exec _ _).trans exec,?_⟩
  exact (frame.textWord entry (r:=logCode s) (by simp [codeRegions])
    (by intro eq; have := congrArg Region.size eq; change 64=224 at this; omega)
    (by change 4*i.val+4≤64; have := i.isLt; omega)).trans word

theorem StackFrame.lowerWritable {s : State} {m : Memory} (frame : StackFrame s m) (entry : Entry s enr) :
    m.canWrite (stack s).base 96 = true := by
  have agree (a : Address) (n : Nat) :
      m.allPerm (fun p => p.w && !p.x) a n = s.mem.allPerm (fun p => p.w && !p.x) a n := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih => simp only [Memory.allPerm,frame.perms,ih]
  unfold Memory.canWrite
  rw [agree]
  simpa only [BitVec.add_zero] using split_grant entry 0 96 (by decide)

theorem bucket_entry {s u : State} (entry : Entry s enr) (phase : RoutePhase s u enr) :
    Discv5.Bucket.ARM64.Entry (bucketLinked s u) := by
  let v := bucketLinked s u
  have frame : StackFrame s v.mem := phase.frame
  have own : Discv5.Bucket.ARM64.callerCode v = childCode s .bucket := rfl
  have callee : Discv5.Bucket.ARM64.calleeCode v = logCode s := rfl
  have stackEq : Discv5.Bucket.ARM64.stack v = ⟨(stack s).base,96⟩ := by
    unfold Discv5.Bucket.ARM64.stack
    rw [child_stack_base (show v.sp = privateSP s from phase.sp)]
  have ret : Discv5.Bucket.ARM64.continuation v = sitePC s.pc 43 :=
    site_edge _ 42 43 4#64 (by decide)
  have low := entry.below
  have bucketStart : (childPC s.pc .bucket).toNat = s.pc.toNat-944 := by
    unfold childPC
    exact BitVec.toNat_sub_of_le (by change 944≤s.pc.toNat; omega)
  have logStart : (logCode s).base.toNat = s.pc.toNat-8624 := by
    change ((childPC s.pc .bucket)-7680#64).toNat = _
    rw [BitVec.toNat_sub_of_le (by change 7680≤(childPC s.pc .bucket).toNat; rw [bucketStart]; omega),bucketStart]
    change s.pc.toNat-944-7680 = _
    omega
  have localValid := entry.readValid (stateHeader s) (by simp [readRegions])
  have remoteValid := entry.readValid (enrInput s) (by simp [readRegions])
  have localBase : (stateBase s+72#64).toNat = (stateBase s).toNat+72 := by
    change (stateBase s).toNat+2096≤2^64 at localValid
    rw [BitVec.toNat_add,show (72#64).toNat=72 from rfl,Nat.mod_eq_of_lt (by omega)]
  refine {
    running := phase.cursor.running
    callerImage := frame.bucketImage entry
    calleeImage := frame.logImage entry
    callerCodeValid := own.symm ▸ entry.textValid _ (by simp [codeRegions])
    calleeCodeValid := callee.symm ▸ entry.textValid _ (by simp [codeRegions])
    calleeBelow := ?_
    separateCode := ?_
    stackLower := ?_
    stackAligned := phase.sp.symm ▸ local_aligned entry
    stackRead := ?_
    stackWrite := ?_
    statePrefixValid := ?_
    localIdValid := ?_
    candidateIdValid := ?_
    localIdRead := ?_
    candidateIdRead := ?_
    stackSeparate := ?_
    continuationAligned := ret.symm ▸ (entry.ownImage 43).1
    continuationExec := ?_
    continuationOutsideStack := ?_
    continuationSeparate := ?_
  }
  · change 7680≤(childPC s.pc .bucket).toNat
    rw [bucketStart]
    omega
  · rw [callee,own]
    intro a hlog hbucket
    change (logCode s).base.toNat≤a.toNat ∧ a.toNat<(logCode s).base.toNat+64 at hlog
    change (childPC s.pc .bucket).toNat≤a.toNat ∧ a.toNat<(childPC s.pc .bucket).toNat+72 at hbucket
    rw [logStart] at hlog
    rw [bucketStart] at hbucket
    omega
  · change 96≤u.sp.toNat
    rw [phase.sp,privateSP,BitVec.toNat_sub_of_le (by have := entry.stackLower; change 128≤s.sp.toNat; omega)]
    change 96≤s.sp.toNat-128
    have := entry.stackLower
    omega
  · rw [stackEq]
    exact phase.lowerRead
  · rw [stackEq]
    exact frame.lowerWritable entry
  · change (stateBase s).toNat+104≤2^64
    change (stateBase s).toNat+2096≤2^64 at localValid
    omega
  · change (stateBase s+72#64).toNat+32≤2^64
    change (stateBase s).toNat+2096≤2^64 at localValid
    rw [localBase]
    omega
  · change (enrBase s).toNat+32≤2^64
    change (enrBase s).toNat+128≤2^64 at remoteValid
    omega
  · intro i fit
    change u.mem.canRead (stateBase s+72#64+BitVec.ofNat 64 (8*i)) 8 = true
    rw [BitVec.add_assoc,show 72#64=BitVec.ofNat 64 72 from rfl,← BitVec.ofNat_add]
    exact frame.loanRead entry (r:=stateHeader s) (by simp [readRegions])
      (prefix_not_stack s) (72+8*i) 8 (by change 72+8*i+8≤2096; omega)
  · intro i fit
    exact frame.loanRead entry (r:=enrInput s) (by simp [readRegions])
      (enr_not_stack s) (8*i) 8 (by change 8*i+8≤128; omega)
  · rw [stackEq,own,callee]
    intro a inChild
    have within := child_stack_contains (s:=s) inChild
    refine ⟨?_,?_,?_,?_⟩
    · exact entry.stackSeparate _ (by simp [readRegions,codeRegions])
        (by intro eq; have := congrArg Region.size eq; change 72=224 at this; omega) a within
    · exact entry.stackSeparate _ (by simp [readRegions,codeRegions])
        (by intro eq; have := congrArg Region.size eq; change 64=224 at this; omega) a within
    · intro inside
      apply entry.stackSeparate _ (by simp [readRegions,codeRegions]) (prefix_not_stack s) a within
      change (stateBase s+72#64).toNat≤a.toNat ∧ a.toNat<(stateBase s+72#64).toNat+32 at inside
      change (stateBase s).toNat≤a.toNat ∧ a.toNat<(stateBase s).toNat+2096
      rw [localBase] at inside
      omega
    · intro inside
      apply entry.stackSeparate _ (by simp [readRegions,codeRegions]) (enr_not_stack s) a within
      change (enrBase s).toNat≤a.toNat ∧ a.toNat<(enrBase s).toNat+32 at inside
      change (enrBase s).toNat≤a.toNat ∧ a.toNat<(enrBase s).toNat+128
      omega
  · rw [ret,frame.exec]
    exact (entry.ownImage 43).2.1
  · rw [stackEq,ret]
    intro i fit inside
    apply entry.stackSeparate (callerCode s) (by simp [readRegions,codeRegions])
      (by intro eq; have := congrArg Region.size eq; change 444=224 at this; omega) _
      (child_stack_contains inside)
    change (callerCode s).Contains ((callerCode s).base+BitVec.ofNat 64 (4*43)+BitVec.ofNat 64 i)
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact offset_in (entry.textValid _ (by simp [codeRegions])) (by change 4*43+i<444; omega)
  · rw [own,callee,ret]
    refine ⟨child_before_wrapper entry .bucket 43,?_⟩
    intro hit
    change (logCode s).base.toNat≤(sitePC s.pc 43).toNat ∧
      (sitePC s.pc 43).toNat<(logCode s).base.toNat+64 at hit
    have top : s.pc.toNat+444≤2^64 := entry.textValid (callerCode s) (by simp [codeRegions])
    have atSite : (sitePC s.pc 43).toNat=s.pc.toNat+172 := by
      unfold sitePC
      rw [BitVec.toNat_add]
      change (s.pc.toNat+172)%2^64=s.pc.toNat+172
      exact Nat.mod_eq_of_lt (by omega)
    rw [logStart,atSite] at hit
    omega

theorem StackFrame.id_stable {s : State} {m : Memory} (frame : StackFrame s m) (entry : Entry s enr)
    {r : Region} (member : r ∈ readRegions s) (disjoint : r ≠ stack s)
    (atOffset : Nat) (fit : atOffset+32≤r.size) :
    Discv5.LogDistance.ARM64.readNodeId m (r.base+BitVec.ofNat 64 atOffset) =
      Discv5.LogDistance.ARM64.readNodeId s.mem (r.base+BitVec.ofNat 64 atOffset) := by
  have word (i : Nat) (small : i<4) :
      Discv5.LogDistance.ARM64.idWord m (r.base+BitVec.ofNat 64 atOffset) i =
      Discv5.LogDistance.ARM64.idWord s.mem (r.base+BitVec.ofNat 64 atOffset) i := by
    unfold Discv5.LogDistance.ARM64.idWord
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact congrArg (fun x => rev64 x) (frame.loanWord entry member disjoint (atOffset+8*i) (by omega))
  unfold Discv5.LogDistance.ARM64.readNodeId
  rw [word 0 (by decide),word 1 (by decide),word 2 (by decide),word 3 (by decide)]

theorem bucket_run_bounded_recorded {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (phase : RoutePhase s u enr) (new : findIndex s enr = none) :
    ∃ (t : State) (events : List (Observation .bucket)),
      Replay s.pc (continuation s) u
        ([.caller ⟨sitePC s.pc 40,some (scratchBase s+8#64,8),none⟩,marked s 41,marked s 42] ++
          events.map (Event.child .bucket)) t ∧
      Cursor s 43 t ∧ t.sp = privateSP s ∧ StackFrame s t.mem ∧
      SavedFrame s t.mem ∧
      t.readReg64 .x0 = BitVec.ofNat 64 (Discv5.Bucket.reference (view s).localId (decodedRecord s enr).id) ∧
      Discv5.Bucket.ARM64.Nonvolatile (bucketLinked s u) t ∧
      (∀ a, ¬(Region.mk (stack s).base 96).Contains a → t.mem.cells a = u.mem.cells a) ∧
      (∀ j < 96, t.mem.canRead ((stack s).base+BitVec.ofNat 64 j) 1 = true) ∧ events.length ≤ 58 ∧
      Discv5.Bucket.ARM64.Completed (bucketLinked s u) t events := by
  let v := bucketLinked s u
  have ready := bucket_entry entry phase
  obtain ⟨t,events,done,limit,_,_⟩ := children.bucket.termination v ready
  have called : Replay s.pc (continuation s) v (events.map (Event.child .bucket)) t := by
    simpa only [List.append_nil] using
      (Replay.child (base:=s.pc) (stop:=continuation s) 42 rfl rfl rfl ready done (.done t))
  have abi := children.bucket.abi v t events ready done
  have safety := children.bucket.memorySafety v t events ready done
  have result := children.bucket.reference v t events ready done
  have localId : Discv5.Bucket.ARM64.recordedLocalId v = (view s).localId := by
    exact phase.frame.id_stable entry (r:=stateHeader s) (by simp [readRegions])
      (prefix_not_stack s) 72 (by change 72+32≤2096; decide)
  have remoteId : Discv5.Bucket.ARM64.recordedCandidateId v = (decodedRecord s enr).id := by
    have same := phase.frame.id_stable entry (r:=enrInput s) (by simp [readRegions])
      (enr_not_stack s) 0 (by change 32≤128; decide)
    simpa only [BitVec.add_zero] using same
  rw [localId,remoteId] at result
  have stackEq : Discv5.Bucket.ARM64.stack v = ⟨(stack s).base,96⟩ := by
    unfold Discv5.Bucket.ARM64.stack
    rw [child_stack_base (show v.sp = privateSP s from phase.sp)]
  have stable (a : Address) (outside : ¬(Region.mk (stack s).base 96).Contains a) :
      t.mem.cells a = u.mem.cells a := safety.2.1 a (stackEq.symm ▸ outside)
  have frame : StackFrame s t.mem :=
    ⟨fun a outside => (stable a (fun hit => outside (child_stack_contains hit))).trans
      (phase.frame.outside a outside),fun a => (safety.2.2 a).trans (phase.frame.perms a)⟩
  have pc := abi.1.trans (site_edge s.pc 42 43 4#64 (by decide))
  let logProof := ARM64.discv5_log_distance.equal
  obtain ⟨mid,log,ran,_,witness⟩ := Discv5.Bucket.ARM64.completed_witness logProof ready
  obtain ⟨same,_⟩ := done.1.unique witness.1 done.2 witness.2
  have readable (j : Nat) (fit : j<96) : t.mem.canRead ((stack s).base+BitVec.ofNat 64 j) 1 = true := by
    rw [same,Discv5.Bucket.ARM64.finished_memory logProof ready ran]
    exact Discv5.Bucket.ARM64.write_bytes_preserves_read _ _ _ _ _ (phase.lowerRead j fit)
  exact ⟨t,events,(bucket_setup entry phase new).append called,
    ⟨frame.loaded entry,abi.2.2.1,pc⟩,abi.2.1.trans phase.sp,frame,
    saved_after_find entry phase.saved frame stable,result,abi.2.2.2.1,stable,readable,limit,done⟩

/-- Projection retaining the bounded bucket-call interface. -/
theorem bucket_run_bounded {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (phase : RoutePhase s u enr) (new : findIndex s enr = none) :
    ∃ (t : State) (events : List (Observation .bucket)),
      Replay s.pc (continuation s) u
        ([.caller ⟨sitePC s.pc 40,some (scratchBase s+8#64,8),none⟩,marked s 41,marked s 42] ++
          events.map (Event.child .bucket)) t ∧
      Cursor s 43 t ∧ t.sp = privateSP s ∧ StackFrame s t.mem ∧
      SavedFrame s t.mem ∧
      t.readReg64 .x0 = BitVec.ofNat 64 (Discv5.Bucket.reference (view s).localId (decodedRecord s enr).id) ∧
      Discv5.Bucket.ARM64.Nonvolatile (bucketLinked s u) t ∧
      (∀ a, ¬(Region.mk (stack s).base 96).Contains a → t.mem.cells a = u.mem.cells a) ∧
      (∀ j < 96, t.mem.canRead ((stack s).base+BitVec.ofNat 64 j) 1 = true) ∧ events.length ≤ 58 := by
  obtain ⟨t,events,run,here,sp,frame,saved,result,kept,stable,readable,limit,_⟩ :=
    bucket_run_bounded_recorded entry children phase new
  exact ⟨t,events,run,here,sp,frame,saved,result,kept,stable,readable,limit⟩

theorem bucket_run {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (phase : RoutePhase s u enr) (new : findIndex s enr = none) :
    ∃ (t : State) (events : List (Observation .bucket)),
      Replay s.pc (continuation s) u
        ([.caller ⟨sitePC s.pc 40,some (scratchBase s+8#64,8),none⟩,marked s 41,marked s 42] ++
          events.map (Event.child .bucket)) t ∧
      Cursor s 43 t ∧ t.sp = privateSP s ∧ StackFrame s t.mem ∧
      SavedFrame s t.mem ∧
      t.readReg64 .x0 = BitVec.ofNat 64 (Discv5.Bucket.reference (view s).localId (decodedRecord s enr).id) ∧
      Discv5.Bucket.ARM64.Nonvolatile (bucketLinked s u) t ∧
      (∀ a, ¬(Region.mk (stack s).base 96).Contains a → t.mem.cells a = u.mem.cells a) ∧
      (∀ j < 96, t.mem.canRead ((stack s).base+BitVec.ofNat 64 j) 1 = true) := by
  obtain ⟨t,events,run,cursor,sp,frame,saved,result,kept,stable,readable,_⟩ :=
    bucket_run_bounded entry children phase new
  exact ⟨t,events,run,cursor,sp,frame,saved,result,kept,stable,readable⟩

end Discv5.NodeAdd.ARM64
