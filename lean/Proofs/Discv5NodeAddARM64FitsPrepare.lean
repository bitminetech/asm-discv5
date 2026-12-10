import Proofs.Discv5NodeAddARM64FitsResult
import Proofs.Discv5NodeAddARM64Known

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Model.Closer.ARM64 (compareFlags)
open Discv5.Model.NodeCount.ARM64 (writeAt write_other eval_load8)

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem Cursor.loadByte {initial s : State} {i j : Site} (entry : Entry initial enr) (here : Cursor initial i s)
    (dst src : BitVec 5) (off : Address) (valid : dst ≠ 31#5)
    (readable : s.mem.canRead (s.readReg64 (.gpr src)+off) 1 = true)
    (code : instructions[i.val]! = .ldr .W32 .B8 false (.gpr dst) (.Offset (.gpr src) off))
    (edge : BitVec.ofNat 64 (4*i.val)+4#64 = BitVec.ofNat 64 (4*j.val)) :
    let address := s.readReg64 (.gpr src)+off
    let t := writeAt s dst ((s.mem.read8 address).zeroExtend 64) (sitePC initial.pc j)
    Replay initial.pc (continuation initial) s [.caller ⟨sitePC initial.pc i,some (address,1),none⟩] t ∧
      Cursor initial j t := by
  let address := s.readReg64 (.gpr src)+off
  let t := writeAt s dst ((s.mem.read8 address).zeroExtend 64) (sitePC initial.pc j)
  have step : (program initial.pc).evalInst instructions[i.val]! s = t := by
    rw [code]
    change execInstWithSvc noSyscalls (.ldr .W32 .B8 false (.gpr dst) (.Offset (.gpr src) off)) s = _
    rw [eval_load8 s dst src off valid readable,here.pc,site_edge _ _ _ 4#64 edge]
  have result := here.retire entry step rfl rfl rfl
  rw [code] at result
  change (Replay initial.pc (continuation initial) s [.caller ⟨s.pc,some (address,1),none⟩] t ∧ Cursor initial j t) at result
  rwa [here.pc] at result

def knownFitsLinked (s u : State) (enr : EthLib.Networking.Enr.Enr) (i : Nat) : State :=
  let fresh := (knownCmp s u enr i).setPC (sitePC s.pc 31)
  let a := writeAt fresh 0 (scratchBase s) (sitePC s.pc 32)
  let b := writeAt a 1 (endpointBase s) (sitePC s.pc 33)
  let c := writeAt b 2 (((view s).slots i).bucket.zeroExtend 64) (sitePC s.pc 34)
  let d := writeAt c 3 (slotAddress (view s) i) (sitePC s.pc 35)
  linked s d 35 (childPC s.pc .fits)

def knownFitsEvents (s : State) (i : Nat) : List Event :=
  knownTrace s i ++ [marked s 30,marked s 31,marked s 32,
      .caller ⟨sitePC s.pc 33,some (slotAddress (view s) i+105#64,1),none⟩,
      marked s 34,marked s 35]

theorem known_fits_setup {s u : State} (entry : Entry s enr) (phase : RoutePhase s u enr)
    {i : Nat} (known : findIndex s enr = some i)
    (fresh : ((view s).slots i).sequence.toNat < enr.seq.toNat) :
    Replay s.pc (continuation s) u (knownFitsEvents s i) (knownFitsLinked s u enr i) ∧
      FitsSetup s (knownFitsLinked s u enr i) enr 36 := by
  obtain ⟨start,at30⟩ := known_cmp entry phase known
  have width : (incomingSequence enr).toNat = enr.seq.toNat := by
    unfold incomingSequence
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
    exact enr.seq.toBitVec.isLt
  have test : ConditionHolds .LS (knownCmp s u enr i).pstate = false := by
    change ConditionHolds .LS (compareFlags (incomingSequence enr) ((view s).slots i).sequence) = false
    rw [cmp_ls,width,decide_eq_false (by omega : ¬enr.seq.toNat≤((view s).slots i).sequence.toNat)]
  obtain ⟨branch,at31⟩ := at30.conditional (j:=31) entry .LS 296#64 false rfl test (by decide)
  let v := (knownCmp s u enr i).setPC (sitePC s.pc 31)
  have cursor : Cursor s 31 v := at31
  have hdr : v.readReg64 (.gpr 28) = scratchBase s := rfl.trans phase.header
  obtain ⟨move0,at32⟩ := cursor.move (j:=32) entry 0 28 (by decide) rfl (by decide)
  rw [hdr] at move0 at32
  let a := writeAt v 0 (scratchBase s) (sitePC s.pc 32)
  have next : Cursor s 32 a := at32
  obtain ⟨move1,at33⟩ := next.add (j:=33) entry 1 .sp 96 rfl (by decide)
  have endpoint : a.readReg64 .sp + (96 : BitVec 12).zeroExtend 64 = endpointBase s := by
    change u.sp+96#64 = privateSP s+96#64
    rw [phase.sp]
  rw [endpoint] at move1 at33
  let b := writeAt a 1 (endpointBase s) (sitePC s.pc 33)
  have next : Cursor s 33 b := at33
  have pick : u.readReg64 (.gpr 21) = slotAddress (view s) i := by
    rw [phase.selection,known]
    rfl
  have pickB : b.readReg64 (.gpr 21) = slotAddress (view s) i := rfl.trans pick
  have fit : i<442 := find_in_range (table:=(view s)) (record:=decodedRecord s enr) known
  have marker : b.mem.canRead (b.readReg64 (.gpr 21)+105#64) 1 = true := by
    rw [pickB]
    exact phase.frame.nodeRead entry fit (off:=105) (by decide)
  obtain ⟨load,at34⟩ := next.loadByte (j:=34) entry 2 21 105#64 (by decide) marker rfl (by decide)
  have stored : b.mem.read8 (slotAddress (view s) i+105#64) = ((view s).slots i).bucket :=
    phase.frame.nodeByte entry fit (off:=105) (by decide)
  rw [pickB,stored] at load at34
  let c := writeAt b 2 (((view s).slots i).bucket.zeroExtend 64) (sitePC s.pc 34)
  have final : Cursor s 34 c := at34
  have pickC : c.readReg64 (.gpr 21) = slotAddress (view s) i := rfl.trans pick
  obtain ⟨move3,at35⟩ := final.move (j:=35) entry 3 21 (by decide) rfl (by decide)
  rw [pickC] at move3 at35
  have target := (call_destination s.pc (i:=35) (callee:=.fits) (delta:=-444#64) (by decide)).2.2
  have call := at35.link entry (-444#64) _ rfl target
  exact ⟨start.append (branch.append (move0.append (move1.append (load.append (move3.append call))))),
    ⟨phase.cursor.running,rfl,site_edge _ 35 36 4#64 (by decide),phase.sp,rfl,rfl,phase.frame,
      phase.endpoint,phase.endpointAvailable,phase.endpointRead,phase.lowerRead⟩⟩

def selectedBucket (s : State) (enr : EthLib.Networking.Enr.Enr) : Address :=
  BitVec.ofNat 64 (Discv5.Bucket.reference (view s).localId (decodedRecord s enr).id)

def newFitsLinked (s u : State) (enr : EthLib.Networking.Enr.Enr) : State :=
  let a := writeAt u 22 (selectedBucket s enr) (sitePC s.pc 44)
  let b := writeAt a 0 (scratchBase s) (sitePC s.pc 45)
  let c := writeAt b 1 (endpointBase s) (sitePC s.pc 46)
  let d := writeAt c 2 (selectedBucket s enr) (sitePC s.pc 47)
  let e := writeAt d 3 0#64 (sitePC s.pc 48)
  linked s e 48 (childPC s.pc .fits)

theorem new_fits_after_bucket {s u : State} (entry : Entry s enr)
    (cursor : Cursor s 43 u) (sp : u.sp = privateSP s)
    (hdr : u.readReg64 (.gpr 28) = scratchBase s)
    (bucket : u.readReg64 .x0 = selectedBucket s enr) :
    Replay s.pc (continuation s) u ([43,44,45,46,47,48].map (marked s)) (newFitsLinked s u enr) := by
  obtain ⟨move22,at44⟩ := cursor.move (j:=44) entry 22 0 (by decide) rfl (by decide)
  change u.readReg64 (.gpr 0) = selectedBucket s enr at bucket
  rw [bucket] at move22 at44
  let a := writeAt u 22 (selectedBucket s enr) (sitePC s.pc 44)
  have cursor : Cursor s 44 a := at44
  obtain ⟨move0,at45⟩ := cursor.move (j:=45) entry 0 28 (by decide) rfl (by decide)
  have prepare : a.readReg64 (.gpr 28) = scratchBase s := rfl.trans hdr
  rw [prepare] at move0 at45
  let b := writeAt a 0 (scratchBase s) (sitePC s.pc 45)
  have cursor : Cursor s 45 b := at45
  obtain ⟨move1,at46⟩ := cursor.add (j:=46) entry 1 .sp 96 rfl (by decide)
  have dest : b.readReg64 .sp + (96 : BitVec 12).zeroExtend 64 = endpointBase s := by
    change u.sp+96#64 = privateSP s+96#64
    rw [sp]
  rw [dest] at move1 at46
  let c := writeAt b 1 (endpointBase s) (sitePC s.pc 46)
  have cursor : Cursor s 46 c := at46
  obtain ⟨move2,at47⟩ := cursor.move (j:=47) entry 2 22 (by decide) rfl (by decide)
  have value : c.readReg64 (.gpr 22) = selectedBucket s enr := by
    exact Discv5.Model.NodeCount.ARM64.write_same u 22 (selectedBucket s enr) (sitePC s.pc 44) (by decide)
  rw [value] at move2 at47
  obtain ⟨zero,at48⟩ := at47.literal (j:=48) entry 3 0 (by decide) rfl (by decide)
  have destination := (call_destination s.pc (i:=48) (callee:=.fits) (delta:=-496#64) (by decide)).2.2
  have call := at48.link entry (-496#64) _ rfl destination
  exact move22.append (move0.append (move1.append (move2.append (zero.append call))))

theorem new_fits_setup_bounded_recorded {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (phase : RoutePhase s u enr) (new : findIndex s enr = none) :
    ∃ t events, Replay s.pc (continuation s) u events (newFitsLinked s t enr) ∧
      FitsSetup s (newFitsLinked s t enr) enr 49 ∧ SavedFrame s t.mem ∧
      t.readReg64 (.gpr 19) = enrBase s ∧ t.readReg64 (.gpr 20) = recordBase s ∧
      t.readReg64 (.gpr 28) = scratchBase s ∧
      (∃ bucketEvents, events =
        ([.caller ⟨sitePC s.pc 40,some (scratchBase s+8#64,8),none⟩,marked s 41,marked s 42] ++
          bucketEvents.map (Event.child .bucket)) ++ [43,44,45,46,47,48].map (marked s) ∧
        Discv5.Bucket.ARM64.Completed (bucketLinked s u) t bucketEvents) ∧ events.length ≤ 67 := by
  obtain ⟨t,events,called,at43,sp,frame,saved,result,kept,stable,readable,limit,done⟩ :=
    bucket_run_bounded_recorded entry children phase new
  have hdr : t.readReg64 (.gpr 28) = scratchBase s :=
    (kept 28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (rfl.trans phase.header)
  have key : t.readReg64 (.gpr 19) = enrBase s :=
    (kept 19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (rfl.trans phase.enrPointer)
  have recPtr : t.readReg64 (.gpr 20) = recordBase s :=
    (kept 20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (rfl.trans phase.recordPointer)
  have legs := new_fits_after_bucket entry at43 sp hdr result
  refine ⟨t,_,called.append legs,
    ⟨at43.running,rfl,site_edge _ 48 49 4#64 (by decide),sp,rfl,rfl,frame,
      (endpoint_after_find entry stable).trans phase.endpoint,phase.endpointAvailable,
      endpoint_read_after_child entry stable phase.endpointRead,readable⟩,saved,key,recPtr,hdr,⟨events,rfl,done⟩,?_⟩
  simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]
  omega

/-- Projection retaining the bounded new-node setup interface. -/
theorem new_fits_setup_bounded {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (phase : RoutePhase s u enr) (new : findIndex s enr = none) :
    ∃ t events, Replay s.pc (continuation s) u events (newFitsLinked s t enr) ∧
      FitsSetup s (newFitsLinked s t enr) enr 49 ∧ SavedFrame s t.mem ∧
      t.readReg64 (.gpr 19) = enrBase s ∧ t.readReg64 (.gpr 20) = recordBase s ∧
      t.readReg64 (.gpr 28) = scratchBase s ∧ events.length ≤ 67 := by
  obtain ⟨t,events,run,setup,saved,key,record,hdr,_,bound⟩ := new_fits_setup_bounded_recorded entry children phase new
  exact ⟨t,events,run,setup,saved,key,record,hdr,bound⟩

theorem new_fits_setup {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (phase : RoutePhase s u enr) (new : findIndex s enr = none) :
    ∃ t events, Replay s.pc (continuation s) u events (newFitsLinked s t enr) ∧
      FitsSetup s (newFitsLinked s t enr) enr 49 ∧ SavedFrame s t.mem ∧
      t.readReg64 (.gpr 19) = enrBase s ∧ t.readReg64 (.gpr 20) = recordBase s ∧
      t.readReg64 (.gpr 28) = scratchBase s := by
  obtain ⟨t,events,run,setup,saved,key,record,hdr,_⟩ := new_fits_setup_bounded entry children phase new
  exact ⟨t,events,run,setup,saved,key,record,hdr⟩

end Discv5.NodeAdd.ARM64
