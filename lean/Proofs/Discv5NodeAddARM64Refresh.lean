import Proofs.Discv5NodeAddARM64Install

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in write64_bytes wordBytes)
open Discv5.EntrySet.ARM64 (piece read_piece within_piece)
open Discv5.Model.NodeCount.ARM64 (writeAt write_same)

set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

theorem install_word {s u : State} {i off : Nat} {site next : Site} {bucket : Address}
    (entry : Entry s enr) (fit : i<442) (space : off+8≤448)
    (phase : InstallPhase s u site i bucket) (value : Address)
    (reg : u.readReg64 (.gpr 9) = value)
    (code : instructions[site.val]! = .str .X64 (.gpr 9) (.Offset (.gpr 21) (BitVec.ofNat 64 off)))
    (edge : BitVec.ofNat 64 (4*site.val)+4#64 = BitVec.ofNat 64 (4*next.val)) :
    let a := slotAddress (view s) i+BitVec.ofNat 64 off
    let v := patchedPC u (u.mem.write64 a value) (sitePC s.pc next)
    Replay s.pc (continuation s) u [.caller ⟨sitePC s.pc site,none,some (a,8)⟩] v ∧
      InstallPhase s v next i bucket := by
  have writable : u.mem.canWrite (u.readReg64 (.gpr 21)+BitVec.ofNat 64 off) 8 = true := by
    rw [phase.run.chosen]
    exact phase.run.frame.nodeWritable entry fit space
  have frame := phase.run.frame.nodeWord entry fit space value
  have text : ImageLoaded s.pc (u.mem.write64 (u.readReg64 (.gpr 21)+BitVec.ofNat 64 off) (u.readReg64 (.gpr 9))) := by
    rw [phase.run.chosen,reg]
    exact frame.loaded entry fit
  obtain ⟨ran,cursor⟩ := phase.run.cursor.storeWord (j:=next) entry 9 21 (BitVec.ofNat 64 off) writable code edge text
  rw [phase.run.chosen,reg] at ran cursor
  refine ⟨ran,⟨phase.run.afterWord entry fit space value cursor,phase.header,phase.marker,phase.bucketReg,?_⟩⟩
  intro a timer
  have same : (u.mem.write64 (slotAddress (view s) i+BitVec.ofNat 64 off) value).cells a = u.mem.cells a := by
    rw [write64_bytes]
    apply Discv5.Copy.ARM64.writeBytes_outside
    intro hit
    exact refresh_apart entry fit a timer
      (within_piece (selectedRegion s i) (slot_region entry fit) space hit)
  exact same.trans (phase.refresh a timer)

def stampSlot (s : State) (i : Nat) (m : Memory) : Memory :=
  (m.write64 (slotAddress (view s) i+120#64) (now s)).write64
    (slotAddress (view s) i+128#64) (now s)

theorem stamp_slot_bounded_recorded {s u : State} {i : Nat} {bucket : Address}
    (entry : Entry s enr) (fit : i<442) (phase : InstallPhase s u 75 i bucket) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ InstallPhase s t 78 i bucket ∧
      t.readReg64 (.gpr 9)=now s ∧ t.mem = stampSlot s i u.mem ∧ CommitEvents s events ∧ events.length ≤ 3 := by
  have readable : u.mem.canRead (u.readReg64 (.gpr 28)+24#64) 8 = true := by
    rw [phase.header]
    exact phase.run.frame.loanRead entry fit (r:=scratch s) (by simp [readRegions]) (scratch_not_stack s)
      (by simp) 24 8 (by change 24+8≤32; decide)
  obtain ⟨loaded,at76⟩ := phase.run.cursor.load (j:=76) entry 9 28 24#64 (by decide) readable rfl (by decide)
  have tick : u.mem.read64 (scratchBase s+24#64) = now s :=
    phase.run.frame.loanWord entry fit (r:=scratch s) (by simp [readRegions]) (scratch_not_stack s)
      (by simp) (off:=24) (by change 24+8≤32; decide)
  rw [phase.header,tick] at loaded at76
  let t := writeAt u 9 (now s) (sitePC s.pc 76)
  have ready : InstallPhase s t 76 i bucket :=
    ⟨⟨at76,phase.run.sp,phase.run.frame,phase.run.saved,phase.run.endpoint,phase.run.endpointRead,
      phase.run.remote,phase.run.record,phase.run.chosen⟩,phase.header,phase.marker,phase.bucketReg,phase.refresh⟩
  have timestamp : t.readReg64 (.gpr 9)=now s := write_same _ _ _ _ (by decide)
  obtain ⟨wrote,at77⟩ := install_word (next:=77) entry fit (off:=120) (by decide) ready _ timestamp rfl (by decide)
  obtain ⟨finished,at78⟩ := install_word (next:=78) entry fit (off:=128) (by decide) at77 _ timestamp rfl (by decide)
  exact ⟨_,_,loaded.append (wrote.append finished),at78,timestamp,rfl,.append (.readScratch 75 24 (by decide)) (.append (.writeSlot 76 i 120 fit (by decide)) (.writeSlot 77 i 128 fit (by decide))),by simp⟩

theorem stamp_slot_bounded {s u : State} {i : Nat} {bucket : Address}
    (entry : Entry s enr) (fit : i<442) (phase : InstallPhase s u 75 i bucket) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ InstallPhase s t 78 i bucket ∧
      t.readReg64 (.gpr 9)=now s ∧ t.mem = stampSlot s i u.mem ∧ events.length ≤ 3 := by
  obtain ⟨t,events,run,phase,value,memory,_,bound⟩ := stamp_slot_bounded_recorded entry fit phase
  exact ⟨t,events,run,phase,value,memory,bound⟩

theorem stamp_slot {s u : State} {i : Nat} {bucket : Address}
    (entry : Entry s enr) (fit : i<442) (phase : InstallPhase s u 75 i bucket) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ InstallPhase s t 78 i bucket ∧
      t.readReg64 (.gpr 9)=now s ∧ t.mem = stampSlot s i u.mem := by
  obtain ⟨t,events,run,phase,value,memory,_⟩ := stamp_slot_bounded entry fit phase
  exact ⟨t,events,run,phase,value,memory⟩

def refreshedSchedule (s : State) (m : Memory) : Memory :=
  if (view s).nextRefresh = 0#64 then m.write64 (stateBase s+168#64) (now s+1000#64) else m

theorem schedule_refresh_bounded_recorded {s u : State} {i : Nat} {bucket : Address}
    (entry : Entry s enr) (fit : i<442) (phase : InstallPhase s u 78 i bucket)
    (stamp : u.readReg64 (.gpr 9)=now s) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CopyPhase s t 83 i ∧
      t.mem=refreshedSchedule s u.mem ∧ CommitEvents s events ∧ events.length ≤ 5 := by
  have pointerRead : u.mem.canRead (u.readReg64 (.gpr 28)+8#64) 8 = true := by
    rw [phase.header]
    exact phase.run.frame.loanRead entry fit (r:=scratch s) (by simp [readRegions]) (scratch_not_stack s)
      (by simp) 8 8 (by change 8+8≤32; decide)
  obtain ⟨pointer,at79⟩ := phase.run.cursor.load (j:=79) entry 10 28 8#64 (by decide) pointerRead rfl (by decide)
  have baseEq : u.mem.read64 (scratchBase s+8#64) = stateBase s :=
    phase.run.frame.loanWord entry fit (r:=scratch s) (by simp [readRegions]) (scratch_not_stack s)
      (by simp) (off:=8) (by change 8+8≤32; decide)
  rw [phase.header,baseEq] at pointer at79
  let a := writeAt u 10 (stateBase s) (sitePC s.pc 79)
  have cursor : Cursor s 79 a := at79
  have baseReg : a.readReg64 (.gpr 10)=stateBase s := write_same _ _ _ _ (by decide)
  have within (j : Nat) (bound : j<8) : (refreshLoan s).Contains (stateBase s+168#64+BitVec.ofNat 64 j) :=
    offset_in (entry.writeValid (refreshLoan s) (by simp [writeRegions])) bound
  have data (j : Nat) (hf : j<8) :
      a.mem.cells (stateBase s+168#64+BitVec.ofNat 64 j) =
        s.mem.cells (stateBase s+168#64+BitVec.ofNat 64 j) := phase.refresh _ (within j hf)
  have read : a.mem.canRead (a.readReg64 (.gpr 10)+168#64) 8 = true := by
    rw [baseReg]
    exact (Discv5.ENREndpoint.ARM64.canRead_same _ _ data).trans
      (read_piece s.mem (stateHeader s) (off:=168) (by change 168+8≤2096; decide)
        (entry.readGrant _ (by simp [readRegions])))
  obtain ⟨timer,at80⟩ := cursor.load (j:=80) entry 11 10 168#64 (by decide) read rfl (by decide)
  have seen : a.mem.read64 (stateBase s+168#64) = (view s).nextRefresh :=
    Discv5.ENREndpoint.ARM64.read64_same _ data
  rw [baseReg,seen] at timer at80
  let b := writeAt a 11 (view s).nextRefresh (sitePC s.pc 80)
  have test : Cursor s 80 b := at80
  obtain ⟨branch,after⟩ := Cursor.nonzeroBranch (yes:=83) (no:=81) entry test 11 12#64 rfl (by decide) (by decide)
  have timerReg : b.readReg64 (.gpr 11) = (view s).nextRefresh := write_same _ _ _ _ (by decide)
  rw [timerReg] at branch after
  by_cases empty : (view s).nextRefresh = 0#64
  · rw [if_pos empty] at branch after
    let c := b.setPC (sitePC s.pc 81)
    have step : Cursor s 81 c := after
    obtain ⟨plus,at82⟩ := step.add (j:=82) entry 9 (.gpr 9) 1000 rfl (by decide)
    have stamped : c.readReg64 (.gpr 9)=now s := rfl.trans stamp
    rw [stamped] at plus at82
    let d := writeAt c 9 (now s+1000#64) (sitePC s.pc 82)
    have cursor : Cursor s 82 d := at82
    have storeVal : d.readReg64 (.gpr 9)=now s+1000#64 := write_same _ _ _ _ (by decide)
    have stateReg : d.readReg64 (.gpr 10)=stateBase s := rfl.trans baseReg
    have writable : d.mem.canWrite (d.readReg64 (.gpr 10)+168#64) 8 = true := by
      rw [stateReg]
      have grant := frame_canWrite phase.run.frame.perms (r:=refreshLoan s)
        (entry.writeGrant (refreshLoan s) (by simp [writeRegions])) (off:=0) (width:=8)
        (by change 0+8≤8; decide)
      change d.mem.canWrite (stateBase s+168#64+0#64) 8 = true at grant
      rwa [BitVec.add_zero] at grant
    have frame := phase.run.frame.refreshWord entry (now s+1000#64)
    have loaded : ImageLoaded s.pc (d.mem.write64 (d.readReg64 (.gpr 10)+168#64) (d.readReg64 (.gpr 9))) := by
      rw [stateReg,storeVal]
      exact frame.loaded entry fit
    obtain ⟨store,at83⟩ := cursor.storeWord (j:=83) entry 9 10 168#64 writable rfl (by decide) loaded
    rw [stateReg,storeVal] at store at83
    have stable (p : Address) (inside : (stack s).Contains p) :
        (u.mem.write64 (stateBase s+168#64) (now s+1000#64)).cells p = u.mem.cells p := by
      rw [write64_bytes]
      apply Discv5.Copy.ARM64.writeBytes_outside
      intro hit
      apply entry.stackSeparate (stateHeader s) (by simp [readRegions]) (prefix_not_stack s) p inside
      apply refresh_in_header entry
      obtain ⟨j,bound,rfl⟩ := hit
      exact within j bound
    have epCells := endpoint_cells_agree entry stable
    refine ⟨_,_,pointer.append (timer.append (branch.append (plus.append store))),⟨at83,phase.run.sp,frame,
      saved_after_commit entry frame fit phase.run.saved stable,
      (endpoint_readback epCells).trans phase.run.endpoint,
      (Discv5.ENREndpoint.ARM64.canRead_same _ _ epCells).trans phase.run.endpointRead,
      phase.run.remote,phase.run.record,phase.run.chosen⟩,?_,.append (.readScratch 78 8 (by decide)) (.append (.readState 79 168 (by decide)) (.append (.marked [80]) (.append (.marked [81]) (.writeRefresh 82)))),by simp⟩
    exact (if_pos empty).symm
  · rw [if_neg empty] at branch after
    exact ⟨_,_,pointer.append (timer.append branch),
      ⟨after,phase.run.sp,phase.run.frame,phase.run.saved,phase.run.endpoint,phase.run.endpointRead,
        phase.run.remote,phase.run.record,phase.run.chosen⟩,(if_neg empty).symm,.append (.readScratch 78 8 (by decide)) (.append (.readState 79 168 (by decide)) (.marked [80])),by simp⟩

theorem schedule_refresh_bounded {s u : State} {i : Nat} {bucket : Address}
    (entry : Entry s enr) (fit : i<442) (phase : InstallPhase s u 78 i bucket)
    (stamp : u.readReg64 (.gpr 9)=now s) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CopyPhase s t 83 i ∧
      t.mem=refreshedSchedule s u.mem ∧ events.length ≤ 5 := by
  obtain ⟨t,events,run,phase,memory,_,bound⟩ := schedule_refresh_bounded_recorded entry fit phase stamp
  exact ⟨t,events,run,phase,memory,bound⟩

theorem schedule_refresh {s u : State} {i : Nat} {bucket : Address}
    (entry : Entry s enr) (fit : i<442) (phase : InstallPhase s u 78 i bucket)
    (stamp : u.readReg64 (.gpr 9)=now s) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CopyPhase s t 83 i ∧
      t.mem=refreshedSchedule s u.mem := by
  obtain ⟨t,events,run,phase,memory,_⟩ := schedule_refresh_bounded entry fit phase stamp
  exact ⟨t,events,run,phase,memory⟩

theorem install_ready_bounded_recorded {s u : State} {bucket : Address} (entry : Entry s enr) (children : CheckedChildren)
    (phase : Selected s u bucket) {i : Nat} (chosen : chosenSlot s bucket = some i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CopyPhase s t 83 i ∧
      t.mem=refreshedSchedule s (stampSlot s i (tagSlot s i bucket
        (Discv5.Zero.ARM64.fill u.mem (slotAddress (view s) i) 448))) ∧ CommitEvents s events ∧ events.length ≤ 1811 := by
  have fit := chosen_in_range chosen
  obtain ⟨a,events1,zero,at73,m1,e1,b1⟩ := clear_slot_bounded_recorded entry children phase chosen
  obtain ⟨b,events2,tag,at75,m2,e2,b2⟩ := tag_slot_bounded_recorded entry fit at73
  obtain ⟨c,events3,stamp,at78,tick,m3,e3,b3⟩ := stamp_slot_bounded_recorded entry fit at75
  obtain ⟨t,events4,refresh,at83,m4,e4,b4⟩ := schedule_refresh_bounded_recorded entry fit at78 tick
  refine ⟨t,_,zero.append (tag.append (stamp.append refresh)),at83,by rw [m4,m3,m2,m1],.append e1 (.append e2 (.append e3 e4)),?_⟩
  simp only [List.length_append]
  omega

theorem install_ready_bounded {s u : State} {bucket : Address} (entry : Entry s enr) (children : CheckedChildren)
    (phase : Selected s u bucket) {i : Nat} (chosen : chosenSlot s bucket = some i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CopyPhase s t 83 i ∧
      t.mem=refreshedSchedule s (stampSlot s i (tagSlot s i bucket
        (Discv5.Zero.ARM64.fill u.mem (slotAddress (view s) i) 448))) ∧ events.length ≤ 1811 := by
  obtain ⟨t,events,run,phase,memory,_,bound⟩ := install_ready_bounded_recorded entry children phase chosen
  exact ⟨t,events,run,phase,memory,bound⟩

theorem install_ready {s u : State} {bucket : Address} (entry : Entry s enr) (children : CheckedChildren)
    (phase : Selected s u bucket) {i : Nat} (chosen : chosenSlot s bucket = some i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CopyPhase s t 83 i ∧
      t.mem=refreshedSchedule s (stampSlot s i (tagSlot s i bucket
        (Discv5.Zero.ARM64.fill u.mem (slotAddress (view s) i) 448))) := by
  obtain ⟨t,events,run,phase,memory,_⟩ := install_ready_bounded entry children phase chosen
  exact ⟨t,events,run,phase,memory⟩

end Discv5.NodeAdd.ARM64
