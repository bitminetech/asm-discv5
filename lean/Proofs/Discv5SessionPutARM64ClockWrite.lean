import Proofs.Discv5SessionPutARM64Keys
import Proofs.Discv5SessionPutARM64Marker
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt eval_load64 eval_move write_same)
set_option linter.unusedSimpArgs false

theorem clock_load_marker {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (48 : Site))
    (stops : ∀ i : Site, 48 ≤ i.val → i.val ≤ 50 → sitePC base i ≠ stop)
    (rd : s.mem.canRead (s.readReg64 (.gpr 28)+24#64) 8 = true) :
    ∃ trace t, Replay base stop s trace t ∧ t.pc = sitePC base (51 : Site) ∧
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
  refine ⟨_,t,Replay.append first run,?_,by simpa only [u9] using marker,?_,?_,?_,?_⟩
  all_goals
    simp [t,aa,bb,u,writeAt,program,Program.evalInst,execInstWithSvc,execAddSubImm,execCondSelect,
      evalAddSub,ConditionHolds,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
      State.advancePC,State.setPC,State.setPState,RegFile.read,RegFile.write,pc,sitePC] <;> try bv_omega

theorem marker_store {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (51 : Site)) (outside : s.pc ≠ stop)
    (wr : s.mem.canWrite (s.readReg64 (.gpr 23)+64#64) 8 = true) :
    ∃ trace t, Replay base stop s trace t ∧ t.pc = sitePC base (52 : Site) ∧
      trace = [⟨sitePC base (51 : Site),none,some (s.readReg64 (.gpr 23)+64#64,8)⟩] ∧
      t.mem = s.mem.write64 (s.readReg64 (.gpr 23)+64#64) (s.readReg64 (.gpr 9)) ∧
      t.status = s.status ∧ t.sp = s.sp ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧ t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) := by
  let a : Instr := .str .X64 (.gpr 9) (.Offset (.gpr 23) 64)
  let t := (program base).evalInst a s
  have da : instructions[51]! = a := by decide +kernel
  have f : (program base).fetchMem s.mem s.pc = some a := by rw [pc]; simpa only [da] using fetch_image loaded (51 : Site)
  have run : Replay base stop s [observe s a] t := .next running outside f (.done _)
  simp [State.readReg64,RegFile.read] at wr
  refine ⟨_,t,run,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    simp [t,a,observe,program,Program.evalInst,execInstWithSvc,execStr,checkAddrSPAligned,checkRegSPAligned,
      AddrMode.baseReg,evalAddrMode,State.readReg64,State.writeReg64,State.advancePC,State.setPC,State.setMem,
      RegFile.read,RegFile.write,Memory.writeSized,wr,pc,sitePC] <;> try bv_omega
theorem clock_marker_store {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (48 : Site))
    (stops : ∀ i : Site, 48 ≤ i.val → i.val ≤ 51 → sitePC base i ≠ stop)
    (rd : s.mem.canRead (s.readReg64 (.gpr 28)+24#64) 8 = true)
    (wr : s.mem.canWrite (s.readReg64 (.gpr 23)+64#64) 8 = true) :
    ∃ trace t, Replay base stop s trace t ∧ t.pc = sitePC base (52 : Site) ∧
      t.mem = s.mem.write64 (s.readReg64 (.gpr 23)+64#64)
        (saturatedMarker (s.mem.read64 (s.readReg64 (.gpr 28)+24#64))) ∧
      t.status = s.status ∧ t.sp = s.sp ∧ t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) := by
  obtain ⟨first,u,run,upc,marker,mem,status,usp,slot⟩ := clock_load_marker loaded running pc
    (fun i hi hj => stops i hi (by omega)) rd
  have image : ImageLoaded base u.mem := mem ▸ loaded
  have urun : u.status = .Running := status.trans running
  have uw : u.mem.canWrite (u.readReg64 (.gpr 23)+64#64) 8 = true := by simpa only [mem,slot] using wr
  obtain ⟨last,t,run2,tpc,_,tm,ts,tsp,t23,_⟩ := marker_store image urun upc (upc ▸ stops 51 (by decide) (by decide)) uw
  refine ⟨_,t,Replay.append run run2,tpc,?_,ts.trans status,tsp.trans usp,t23.trans slot⟩
  simpa only [mem,slot,marker] using tm
theorem single_write_image {base : Address} {mem : Memory} {a x : Address}
    (loaded : ImageLoaded base mem)
    (separate : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Zero.ARM64.Within a 8 (sitePC base i + BitVec.ofNat 64 j)) :
    ImageLoaded base (mem.write64 a x) := by
  intro i
  obtain ⟨aligned,exec,word⟩ := loaded i
  refine ⟨aligned,?_,?_⟩
  · have perms : (mem.write64 a x).perm = mem.perm := by
      funext p
      rw [Discv5.Bucket.ARM64.write64_bytes, Discv5.Copy.ARM64.writeBytes_perm]
    simpa [Memory.canExec,Memory.allPerm,perms] using exec
  · apply (Discv5.Bucket.ARM64.read32_agrees (before := mem) ?_).trans word
    intro j hj
    exact Discv5.Bucket.ARM64.write64_outside mem a _ x (separate i j hj)

theorem counter_clock_store {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (47 : Site))
    (stops : ∀ i : Site, 47 ≤ i.val → i.val ≤ 51 → sitePC base i ≠ stop)
    (wr : s.mem.canWrite (s.readReg64 (.gpr 23)+104#64) 8 = true)
    (separate : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Zero.ARM64.Within (s.readReg64 (.gpr 23)+104#64) 8 (sitePC base i + BitVec.ofNat 64 j))
    (clockLoan : (s.mem.write64 (s.readReg64 (.gpr 23)+104#64) 0#64).canRead (s.readReg64 (.gpr 28)+24#64) 8 = true)
    (markerLoan : (s.mem.write64 (s.readReg64 (.gpr 23)+104#64) 0#64).canWrite (s.readReg64 (.gpr 23)+64#64) 8 = true) :
    let m := s.mem.write64 (s.readReg64 (.gpr 23)+104#64) 0#64
    ∃ trace t, Replay base stop s trace t ∧ t.pc = sitePC base (52 : Site) ∧
      t.mem = m.write64 (s.readReg64 (.gpr 23)+64#64)
        (saturatedMarker (m.read64 (s.readReg64 (.gpr 28)+24#64))) ∧
      t.status = s.status ∧ t.sp = s.sp ∧ t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) := by
  dsimp only
  obtain ⟨first,u,run,upc,_,mem,status,usp,slot,ctx⟩ :=
    counter_store loaded running pc (pc ▸ stops 47 (by decide) (by decide)) wr
  have image : ImageLoaded base u.mem := mem ▸ single_write_image loaded separate
  have urun : u.status = .Running := status.trans running
  have rd : u.mem.canRead (u.readReg64 (.gpr 28)+24#64) 8 = true := by simpa only [mem,ctx] using clockLoan
  have mark : u.mem.canWrite (u.readReg64 (.gpr 23)+64#64) 8 = true := by simpa only [mem,slot] using markerLoan
  obtain ⟨last,t,run2,tpc,tm,ts,tsp,t23⟩ := clock_marker_store image urun upc (fun i hi hj => stops i (by omega) hj) rd mark
  refine ⟨_,t,Replay.append run run2,tpc,?_,ts.trans status,tsp.trans usp,t23.trans slot⟩
  simpa only [mem,slot,ctx] using tm

theorem return_slot_move {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (52 : Site)) (outside : s.pc ≠ stop) :
    ∃ trace t, Replay base stop s trace t ∧ t.pc = sitePC base (53 : Site) ∧
      t.readReg64 .x0 = s.readReg64 (.gpr 23) ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status := by
  let a : Instr := .logicalShift .W64 .ORR .x0 .xzr (.gpr 23) .LSL 0
  let t := writeAt s 0 (s.readReg64 (.gpr 23)) (s.pc+4#64)
  have dec : instructions[52]! = a := by decide +kernel
  have fetch : (program base).fetchMem s.mem s.pc = some a := by rw [pc]; simpa only [dec] using fetch_image loaded (52 : Site)
  have effect : (program base).evalInst a s = t := eval_move s 0 23 (by decide)
  have run : Replay base stop s [observe s a] t := by
    have h := Replay.next running outside fetch (Replay.done ((program base).evalInst a s))
    simpa only [effect] using h
  refine ⟨_,t,run,?_,?_,rfl,rfl,rfl⟩
  · simp [t,writeAt,State.setPC,State.writeReg64,pc,sitePC]; bv_omega
  · change t.readReg64 (.gpr 0) = _
    exact write_same s 0 _ _ (by decide)

end Discv5.SessionPut.ARM64
