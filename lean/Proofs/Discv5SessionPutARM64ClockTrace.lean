import Proofs.Discv5SessionPutARM64ClockLength
import Proofs.Discv5SessionPutARM64RestoreTrace
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt eval_load64 eval_move write_same)
set_option linter.unusedSimpArgs false

theorem clock_load_marker_trace {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (48 : Site))
    (stops : ∀ i : Site, 48 ≤ i.val → i.val ≤ 50 → sitePC base i ≠ stop)
    (rd : s.mem.canRead (s.readReg64 (.gpr 28)+24#64) 8 = true) :
    ∃ trace t, Replay base stop s trace t ∧ trace = [⟨sitePC base (48 : Site),some (s.readReg64 (.gpr 28)+24#64,8),none⟩,⟨sitePC base (49 : Site),none,none⟩,⟨sitePC base (50 : Site),none,none⟩] ∧ t.pc = sitePC base (51 : Site) ∧
      t.readReg64 (.gpr 9) = saturatedMarker (s.mem.read64 (s.readReg64 (.gpr 28)+24#64)) ∧
      t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) := by
  let a : Instr := .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 28) 24)
  let u := writeAt s 9 (s.mem.read64 (s.readReg64 (.gpr 28)+24#64)) (s.pc+4#64)
  have dec : instructions[48]! = a := by decide +kernel
  have fetch : (program base).fetchMem s.mem s.pc = some a := by rw [pc]; simpa only [dec] using fetch_image loaded (48 : Site)
  have effect : (program base).evalInst a s = u := eval_load64 s 9 28 24 (by decide) rd
  have first : Replay base stop s [observe s a] u := by
    have h := Replay.next running (pc ▸ stops 48 (by decide) (by decide)) fetch (Replay.done ((program base).evalInst a s))
    simpa only [effect] using h
  have upc : u.pc = sitePC base (49 : Site) := by simp [u,writeAt,State.setPC,State.writeReg64,pc,sitePC]; bv_omega
  have u9 : u.readReg64 (.gpr 9) = s.mem.read64 (s.readReg64 (.gpr 28)+24#64) := write_same s 9 _ _ (by decide)
  have um : u.mem = s.mem := rfl
  have ur : u.status = .Running := running
  obtain ⟨run,marker⟩ := marker_replay (um ▸ loaded) ur upc (stops 49 (by decide) (by decide)) (stops 50 (by decide) (by decide))
  let aa : Instr := .addSubImm .W64 .ADDS (.gpr 9) (.gpr 9) 1 false
  let bb : Instr := .condSelect .W64 .CSINV (.gpr 9) (.gpr 9) .xzr .CC
  let t := (program base).evalInst bb ((program base).evalInst aa u)
  refine ⟨_,t,Replay.append first run,?_,?_,by simpa only [u9] using marker,?_,?_,?_,?_⟩
  all_goals
    simp [observe,Discv5.SessionFind.ARM64.observe,Discv5.Bucket.ARM64.observe,evalAddrMode,a,t,aa,bb,u,writeAt,program,Program.evalInst,execInstWithSvc,execAddSubImm,execCondSelect,
      evalAddSub,ConditionHolds,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
      State.advancePC,State.setPC,State.setPState,RegFile.read,RegFile.write,pc,sitePC] <;> try bv_omega



theorem clock_marker_store_trace {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (48 : Site))
    (stops : ∀ i : Site, 48 ≤ i.val → i.val ≤ 51 → sitePC base i ≠ stop)
    (rd : s.mem.canRead (s.readReg64 (.gpr 28)+24#64) 8 = true)
    (wr : s.mem.canWrite (s.readReg64 (.gpr 23)+64#64) 8 = true) :
    ∃ trace t, Replay base stop s trace t ∧ trace = [⟨sitePC base (48 : Site),some (s.readReg64 (.gpr 28)+24#64,8),none⟩,⟨sitePC base (49 : Site),none,none⟩,⟨sitePC base (50 : Site),none,none⟩,⟨sitePC base (51 : Site),none,some (s.readReg64 (.gpr 23)+64#64,8)⟩] ∧ t.pc = sitePC base (52 : Site) ∧
      t.mem = s.mem.write64 (s.readReg64 (.gpr 23)+64#64)
        (saturatedMarker (s.mem.read64 (s.readReg64 (.gpr 28)+24#64))) ∧
      t.status = s.status ∧ t.sp = s.sp ∧ t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) := by
  obtain ⟨first,u,run,flen,upc,marker,mem,status,usp,slot⟩ := clock_load_marker_trace loaded running pc
    (fun i hi hj => stops i hi (by omega)) rd
  have image : ImageLoaded base u.mem := mem ▸ loaded
  have urun : u.status = .Running := status.trans running
  have uw : u.mem.canWrite (u.readReg64 (.gpr 23)+64#64) 8 = true := by simpa only [mem,slot] using wr
  obtain ⟨last,t,run2,tpc,leq,tm,ts,tsp,t23,_⟩ := marker_store image urun upc (upc ▸ stops 51 (by decide) (by decide)) uw
  refine ⟨_,t,Replay.append run run2,by simp only [flen,leq,slot,List.cons_append,List.nil_append],tpc,?_,ts.trans status,tsp.trans usp,t23.trans slot⟩
  simpa only [mem,slot,marker] using tm


theorem return_slot_move_trace {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (52 : Site)) (outside : s.pc ≠ stop) :
    ∃ trace t, Replay base stop s trace t ∧ trace = [⟨sitePC base (52 : Site),none,none⟩] ∧ t.pc = sitePC base (53 : Site) ∧
      t.readReg64 .x0 = s.readReg64 (.gpr 23) ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status := by
  let a : Instr := .logicalShift .W64 .ORR .x0 .xzr (.gpr 23) .LSL 0
  let t := writeAt s 0 (s.readReg64 (.gpr 23)) (s.pc+4#64)
  have dec : instructions[52]! = a := by decide +kernel
  have fetch : (program base).fetchMem s.mem s.pc = some a := by rw [pc]; simpa only [dec] using fetch_image loaded (52 : Site)
  have effect : (program base).evalInst a s = t := eval_move s 0 23 (by decide)
  have run : Replay base stop s [observe s a] t := by
    have h := Replay.next running outside fetch (Replay.done ((program base).evalInst a s))
    simpa only [effect] using h
  refine ⟨_,t,run,?_,?_,?_,rfl,rfl,rfl⟩
  · simp [observe,Discv5.SessionFind.ARM64.observe,Discv5.Bucket.ARM64.observe,a,pc]
  · simp [t,writeAt,State.setPC,State.writeReg64,pc,sitePC]; bv_omega
  · change t.readReg64 (.gpr 0) = _
    exact write_same s 0 _ _ (by decide)

end Discv5.SessionPut.ARM64
