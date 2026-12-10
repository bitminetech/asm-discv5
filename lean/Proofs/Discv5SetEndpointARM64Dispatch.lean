import Proofs.Discv5SetEndpointARM64Restore
import Proofs.Discv5BucketARM64Replay

namespace Discv5.SetEndpoint.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read64_same)
open Discv5.EntrySet.ARM64 (piece within_piece)
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)
open Discv5.Model.Closer.ARM64 (compareFlags)

set_option maxRecDepth 9000
set_option maxHeartbeats 1600000

theorem Frame.endpointWord {s : State} {m : Memory} (frame : Frame s m) (entry : Entry s)
    (off : Nat) (fit : off+8 ≤ 32) :
    m.read64 ((endpointRegion s).base+BitVec.ofNat 64 off) =
      s.mem.read64 ((endpointRegion s).base+BitVec.ofNat 64 off) := by
  apply read64_same
  intro i hi
  apply frame.stable entry (r:=endpointRegion s) (by simp) (by simp)
  apply within_piece (endpointRegion s) (entry.readValid _ (by simp [readRegions])) fit
  exact ⟨i,hi,rfl⟩

def configured (s : State) : State :=
  let a := writeAt (pushed s 6) 19 (s.readReg64 .x0) (sitePC s.pc 8)
  let b := writeAt a 20 (s.readReg64 .x1) (sitePC s.pc 9)
  writeAt b 24 0#64 (sitePC s.pc 10)

theorem configure {s : State} (entry : Entry s) :
    Replay s.pc (continuation s) (pushed s 6) [marked s 7,marked s 8,marked s 9] (configured s) ∧
      Cursor s 10 (configured s) := by
  have start : Cursor s 7 (pushed s 6) :=
    ⟨(spilled_frame entry 6 (by decide)).loaded entry,entry.running,rfl⟩
  obtain ⟨a,ca⟩ := start.move (j:=8) entry 19 0 (by decide) rfl (by decide)
  obtain ⟨b,cb⟩ := ca.move (j:=9) entry 20 1 (by decide) rfl (by decide)
  obtain ⟨c,cc⟩ := cb.literal (j:=10) entry 24 0 (by decide) rfl (by decide)
  exact ⟨a.append (b.append c),cc⟩

def familyReady (s : State) : State :=
  writeAt (configured s) 9 (family s) (sitePC s.pc 11)

theorem read_family {s : State} (entry : Entry s) (start : Cursor s 10 (configured s)) :
    Replay s.pc (continuation s) (configured s)
      [.caller ⟨sitePC s.pc 10,some ((endpointRegion s).base+8#64,8),none⟩] (familyReady s) ∧
      Cursor s 11 (familyReady s) := by
  have mem : Frame s (configured s).mem := Frame.fromStack (spilled_frame entry 6 (by decide))
  have pointer : (configured s).readReg64 (.gpr 20) = (endpointRegion s).base := by
    unfold configured endpointRegion
    rw [write_other _ _ _ _ _ (by decide),write_same _ _ _ _ (by decide)]
  have allow : (configured s).mem.canRead ((configured s).readReg64 (.gpr 20)+8#64) 8 = true := by
    rw [pointer]
    exact endpoint_read mem entry 8 8 (by decide)
  obtain ⟨path,done⟩ := start.load (j:=11) entry 9 20 8#64 (by decide) allow rfl (by decide)
  rw [pointer,mem.endpointWord entry 8 (by decide)] at path done
  exact ⟨path,done⟩

def dispatchSite (s : State) : Site :=
  if family s = 4#64 then 13 else if family s = 6#64 then 25 else 51

def dispatchState (s : State) : State :=
  let checked := if family s = 4#64 then 4#64 else 6#64
  compareAt (familyReady s) (family s) checked (sitePC s.pc (dispatchSite s))

def dispatchEvents (s : State) : List Event :=
  [.caller ⟨sitePC s.pc 10,some ((endpointRegion s).base+8#64,8),none⟩,marked s 11,marked s 12] ++
    (if family s = 4#64 then [] else [marked s 23,marked s 24])

theorem dispatch {s : State} (entry : Entry s) (start : Cursor s 10 (configured s)) :
    Replay s.pc (continuation s) (configured s) (dispatchEvents s) (dispatchState s) ∧
      Cursor s (dispatchSite s) (dispatchState s) := by
  obtain ⟨read,ready⟩ := read_family entry start
  have loaded : (familyReady s).readReg64 (.gpr 9) = family s := write_same _ _ _ _ (by decide)
  obtain ⟨caseFour,next⟩ := family_case (mid:=12) (eq:=13) (ne:=23) entry ready 4 44#64
    rfl rfl (by decide) (by decide) (by decide)
  rw [loaded] at caseFour next
  change Replay s.pc (continuation s) (familyReady s) [marked s 11,marked s 12]
    (compareAt (familyReady s) (family s) 4#64 (sitePC s.pc (if family s=4#64 then 13 else 23))) at caseFour
  change Cursor s (if family s=4#64 then 13 else 23)
    (compareAt (familyReady s) (family s) 4#64 (sitePC s.pc (if family s=4#64 then 13 else 23))) at next
  by_cases isFour : family s = 4#64
  · rw [if_pos isFour] at caseFour next
    have run := read.append caseFour
    simp only [dispatchEvents,dispatchState,dispatchSite,if_pos isFour,List.append_nil]
    exact ⟨run,next⟩
  · let u := compareAt (familyReady s) (family s) 4#64 (sitePC s.pc 23)
    rw [if_neg isFour] at caseFour next
    have original : u.readReg64 (.gpr 9) = family s := loaded
    obtain ⟨caseSix,done⟩ := family_case (mid:=24) (eq:=25) (ne:=51) entry next 6 108#64
      rfl rfl (by decide) (by decide) (by decide)
    change u.readReg64 (.gpr 9) = family s at original
    rw [original] at caseSix done
    have run := read.append (caseFour.append caseSix)
    simp only [dispatchEvents,dispatchState,dispatchSite,if_neg isFour]
    exact ⟨run,done⟩

end Discv5.SetEndpoint.ARM64
