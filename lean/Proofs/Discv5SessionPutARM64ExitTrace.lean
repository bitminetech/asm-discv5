import Proofs.Discv5SessionPutARM64ExitLength
import Proofs.Discv5SessionPutARM64ClockTrace
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem marker_and_return_trace {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (48 : Site))
    (stops : ∀ i : Site, 48 ≤ i.val → i.val ≤ 59 → sitePC base i ≠ stop)
    (rd : s.mem.canRead (s.readReg64 (.gpr 28)+24#64) 8 = true)
    (wr : s.mem.canWrite (s.readReg64 (.gpr 23)+64#64) 8 = true)
    (separate : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Zero.ARM64.Within (s.readReg64 (.gpr 23)+64#64) 8 (sitePC base i + BitVec.ofNat 64 j))
    (aligned : s.spAligned = true)
    (savedLoans : ∀ j < 12, (markerMem s).canRead (s.sp + BitVec.ofNat 64 (8*j)) 8 = true) :
    ∃ trace t, Replay base stop s trace t ∧ trace = [⟨sitePC base (48 : Site),some (s.readReg64 (.gpr 28)+24#64,8),none⟩,⟨sitePC base (49 : Site),none,none⟩,⟨sitePC base (50 : Site),none,none⟩,⟨sitePC base (51 : Site),none,some (s.readReg64 (.gpr 23)+64#64,8)⟩,⟨sitePC base (52 : Site),none,none⟩] ++ restoreEvents base s.sp 0 5 ++ [⟨sitePC base (58 : Site),some (s.sp,16),none⟩,⟨sitePC base (59 : Site),none,none⟩] ∧ t.pc = (markerMem s).read64 (s.sp+8#64) ∧
      t.sp = s.sp+96#64 ∧ t.mem = markerMem s ∧ t.status = s.status ∧
      t.readReg64 .x0 = s.readReg64 (.gpr 23) ∧
      t.readReg64 (.gpr 29) = (markerMem s).read64 s.sp ∧
      t.readReg64 (.gpr 19) = (markerMem s).read64 (s.sp + 16#64) ∧
      t.readReg64 (.gpr 20) = (markerMem s).read64 (s.sp + 24#64) ∧
      t.readReg64 (.gpr 21) = (markerMem s).read64 (s.sp + 32#64) ∧
      t.readReg64 (.gpr 22) = (markerMem s).read64 (s.sp + 40#64) ∧
      t.readReg64 (.gpr 23) = (markerMem s).read64 (s.sp + 48#64) ∧
      t.readReg64 (.gpr 24) = (markerMem s).read64 (s.sp + 56#64) ∧
      t.readReg64 (.gpr 25) = (markerMem s).read64 (s.sp + 64#64) ∧
      t.readReg64 (.gpr 26) = (markerMem s).read64 (s.sp + 72#64) ∧
      t.readReg64 (.gpr 27) = (markerMem s).read64 (s.sp + 80#64) ∧
      t.readReg64 (.gpr 28) = (markerMem s).read64 (s.sp + 88#64) := by
  obtain ⟨first,u,run,flen,upc,mem,status,sp,slot⟩ := clock_marker_store_trace loaded running pc
    (fun i lo hi => stops i lo (by omega)) rd wr
  have memEq : u.mem = markerMem s := mem
  have uimage : ImageLoaded base u.mem := memEq ▸ single_write_image loaded separate
  have urun : u.status = .Running := status.trans running
  obtain ⟨middle,v,run2,mlen,vpc,x0,vm,vsp,vs⟩ := return_slot_move_trace uimage urun upc (upc ▸ stops 52 (by decide) (by decide))
  have vimage : ImageLoaded base v.mem := vm ▸ uimage
  have vrun : v.status = .Running := vs.trans urun
  have va : v.spAligned = true := by simpa [State.spAligned,vsp,sp] using aligned
  have loans : ∀ j < 12, v.mem.canRead (v.sp + BitVec.ofNat 64 (8*j)) 8 = true := by
    simpa only [vm,memEq,vsp,sp] using savedLoans
  have restStops : ∀ i : Site, 53 ≤ i.val → i.val ≤ 59 → sitePC base i ≠ stop := by
    intro i lo hi; exact stops i (by omega) hi
  obtain ⟨last,t,run3,llen,tpc,tsp,tm,ts,tx0,fp,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28⟩ :=
    restore_and_return_trace vimage vrun vpc restStops va loans
  refine ⟨_,t,Replay.append (Replay.append run run2) run3,by simp only [flen,mlen,llen,vsp,sp,List.cons_append,List.nil_append],?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [vm,memEq,vsp,sp] using tpc
  · simpa only [vsp,sp] using tsp
  · exact tm.trans (vm.trans memEq)
  · exact ts.trans (vs.trans status)
  · exact tx0.trans (x0.trans slot)
  · simpa only [vm,memEq,vsp,sp] using fp
  · simpa only [vm,memEq,vsp,sp] using r19
  · simpa only [vm,memEq,vsp,sp] using r20
  · simpa only [vm,memEq,vsp,sp] using r21
  · simpa only [vm,memEq,vsp,sp] using r22
  · simpa only [vm,memEq,vsp,sp] using r23
  · simpa only [vm,memEq,vsp,sp] using r24
  · simpa only [vm,memEq,vsp,sp] using r25
  · simpa only [vm,memEq,vsp,sp] using r26
  · simpa only [vm,memEq,vsp,sp] using r27
  · simpa only [vm,memEq,vsp,sp] using r28
end Discv5.SessionPut.ARM64
