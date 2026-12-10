import Proofs.Discv5SessionPutARM64WriteLength
import Proofs.Discv5SessionPutARM64ExitTrace
import Proofs.Discv5SessionPutARM64CopyReturn
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
set_option linter.unusedSimpArgs false


def writeEvents (base : Address) (s : State) : List Access :=
  [⟨sitePC base (43 : Site),some (s.readReg64 (.gpr 21),16),none⟩,
   ⟨sitePC base (44 : Site),none,some (s.readReg64 (.gpr 23)+72#64,16)⟩,
   ⟨sitePC base (45 : Site),some (s.readReg64 (.gpr 22),16),none⟩,
   ⟨sitePC base (46 : Site),none,some (s.readReg64 (.gpr 23)+88#64,16)⟩,
   ⟨sitePC base (47 : Site),none,some (s.readReg64 (.gpr 23)+104#64,8)⟩,
   ⟨sitePC base (48 : Site),some (s.readReg64 (.gpr 28)+24#64,8),none⟩,
   ⟨sitePC base (49 : Site),none,none⟩,⟨sitePC base (50 : Site),none,none⟩,
   ⟨sitePC base (51 : Site),none,some (s.readReg64 (.gpr 23)+64#64,8)⟩,
   ⟨sitePC base (52 : Site),none,none⟩] ++ restoreEvents base s.sp 0 5 ++
   [⟨sitePC base (58 : Site),some (s.sp,16),none⟩,⟨sitePC base (59 : Site),none,none⟩]

theorem keys_counter_marker_return_trace {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (43 : Site))
    (stops : ∀ i : Site, 43 ≤ i.val → i.val ≤ 59 → sitePC base i ≠ stop)
    (rd0 : s.mem.canRead (s.readReg64 (.gpr 21)) 8 = true)
    (rd1 : s.mem.canRead (s.readReg64 (.gpr 21)+8#64) 8 = true)
    (wr0 : s.mem.canWrite (s.readReg64 (.gpr 23)+72#64) 8 = true)
    (wr1 : s.mem.canWrite (s.readReg64 (.gpr 23)+72#64+8#64) 8 = true)
    (secondLoans : (firstKeyMem s).canRead (s.readReg64 (.gpr 22)) 8 = true ∧
      (firstKeyMem s).canRead (s.readReg64 (.gpr 22)+8#64) 8 = true ∧
      (firstKeyMem s).canWrite (s.readReg64 (.gpr 23)+88#64) 8 = true ∧
      (firstKeyMem s).canWrite (s.readReg64 (.gpr 23)+88#64+8#64) 8 = true)
    (counterLoan : (secondKeyMem s).canWrite (s.readReg64 (.gpr 23)+104#64) 8 = true)
    (clockLoan : (counterMem s).canRead (s.readReg64 (.gpr 28)+24#64) 8 = true)
    (markerLoan : (counterMem s).canWrite (s.readReg64 (.gpr 23)+64#64) 8 = true)
    (codeSeparate : ∀ (i : Site) (j : Nat), j < 4 → ∀ off ∈ [64,72,80,88,96,104],
      ¬Discv5.Zero.ARM64.Within (s.readReg64 (.gpr 23)+BitVec.ofNat 64 off) 8 (sitePC base i + BitVec.ofNat 64 j))
    (aligned : s.spAligned = true)
    (savedLoans : ∀ j < 12, (finalWriteMem s).canRead (s.sp + BitVec.ofNat 64 (8*j)) 8 = true) :
    ∃ trace t, Replay base stop s trace t ∧ trace = writeEvents base s ∧ t.pc = (finalWriteMem s).read64 (s.sp+8#64) ∧
      t.sp = s.sp+96#64 ∧ t.mem = finalWriteMem s ∧ t.status = s.status ∧
      t.readReg64 .x0 = s.readReg64 (.gpr 23) ∧
      t.readReg64 (.gpr 29) = (finalWriteMem s).read64 s.sp ∧
      t.readReg64 (.gpr 19) = (finalWriteMem s).read64 (s.sp + 16#64) ∧
      t.readReg64 (.gpr 20) = (finalWriteMem s).read64 (s.sp + 24#64) ∧
      t.readReg64 (.gpr 21) = (finalWriteMem s).read64 (s.sp + 32#64) ∧
      t.readReg64 (.gpr 22) = (finalWriteMem s).read64 (s.sp + 40#64) ∧
      t.readReg64 (.gpr 23) = (finalWriteMem s).read64 (s.sp + 48#64) ∧
      t.readReg64 (.gpr 24) = (finalWriteMem s).read64 (s.sp + 56#64) ∧
      t.readReg64 (.gpr 25) = (finalWriteMem s).read64 (s.sp + 64#64) ∧
      t.readReg64 (.gpr 26) = (finalWriteMem s).read64 (s.sp + 72#64) ∧
      t.readReg64 (.gpr 27) = (finalWriteMem s).read64 (s.sp + 80#64) ∧
      t.readReg64 (.gpr 28) = (finalWriteMem s).read64 (s.sp + 88#64) := by
  have sep72 : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Zero.ARM64.Within (s.readReg64 (.gpr 23)+72#64) 8 (sitePC base i + BitVec.ofNat 64 j) ∧
      ¬Discv5.Zero.ARM64.Within (s.readReg64 (.gpr 23)+72#64+8#64) 8 (sitePC base i + BitVec.ofNat 64 j) := by
    intro i j hj
    constructor
    · exact codeSeparate i j hj 72 (by simp)
    · have h := codeSeparate i j hj 80 (by simp)
      have eq : s.readReg64 (.gpr 23)+72#64+8#64 = s.readReg64 (.gpr 23)+80#64 := by bv_omega
      simpa only [eq] using h
  have sep88 : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Zero.ARM64.Within (s.readReg64 (.gpr 23)+88#64) 8 (sitePC base i + BitVec.ofNat 64 j) ∧
      ¬Discv5.Zero.ARM64.Within (s.readReg64 (.gpr 23)+88#64+8#64) 8 (sitePC base i + BitVec.ofNat 64 j) := by
    intro i j hj
    constructor
    · exact codeSeparate i j hj 88 (by simp)
    · have h := codeSeparate i j hj 96 (by simp)
      have eq : s.readReg64 (.gpr 23)+88#64+8#64 = s.readReg64 (.gpr 23)+96#64 := by bv_omega
      simpa only [eq] using h
  have sep104 : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Zero.ARM64.Within (s.readReg64 (.gpr 23)+104#64) 8 (sitePC base i + BitVec.ofNat 64 j) := by
    intro i j hj; exact codeSeparate i j hj 104 (by simp)
  have sep64 : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Zero.ARM64.Within (s.readReg64 (.gpr 23)+64#64) 8 (sitePC base i + BitVec.ofNat 64 j) := by
    intro i j hj; exact codeSeparate i j hj 64 (by simp)
  obtain ⟨first,u,run,upc,feq,um,us,usp,u23,u28⟩ := both_key_pairs loaded running pc
    (fun i lo hi => stops i lo (by omega)) rd0 rd1 wr0 wr1 sep72 secondLoans
  have umem : u.mem = secondKeyMem s := by simpa [secondKeyMem] using um
  have im1 : ImageLoaded base (firstKeyMem s) := key_writes_image loaded sep72
  have im2 : ImageLoaded base (secondKeyMem s) := key_writes_image im1 sep88
  have uimage : ImageLoaded base u.mem := umem ▸ im2
  have urun : u.status = .Running := us.trans running
  have uwr : u.mem.canWrite (u.readReg64 (.gpr 23)+104#64) 8 = true := by simpa only [umem,u23] using counterLoan
  obtain ⟨mid,v,run2,vpc,meq,vm,vs,vsp,v23,v28⟩ := counter_store uimage urun upc
    (upc ▸ stops 47 (by decide) (by decide)) uwr
  have vmem : v.mem = counterMem s := by
    unfold counterMem
    rw [umem,u23] at vm
    exact vm
  have vslot : v.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) := v23.trans u23
  have vctx : v.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) := v28.trans u28
  have vstack : v.sp = s.sp := vsp.trans usp
  have vimage : ImageLoaded base v.mem := by
    rw [vmem]
    exact single_write_image im2 sep104
  have vrun : v.status = .Running := vs.trans urun
  have vrd : v.mem.canRead (v.readReg64 (.gpr 28)+24#64) 8 = true := by simpa only [vmem,vctx] using clockLoan
  have vwr : v.mem.canWrite (v.readReg64 (.gpr 23)+64#64) 8 = true := by simpa only [vmem,vslot] using markerLoan
  have vsep : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Zero.ARM64.Within (v.readReg64 (.gpr 23)+64#64) 8 (sitePC base i + BitVec.ofNat 64 j) := by
    simpa only [vslot] using sep64
  have va : v.spAligned = true := by simpa [State.spAligned,vstack] using aligned
  have markerEq : markerMem v = finalWriteMem s := by
    unfold markerMem finalWriteMem
    rw [vmem,vslot,vctx]
  have saved : ∀ j < 12, (markerMem v).canRead (v.sp + BitVec.ofNat 64 (8*j)) 8 = true := by
    simpa only [markerEq,vstack] using savedLoans
  obtain ⟨last,t,run3,llen,tpc,tsp,tm,ts,tx0,fp,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28⟩ :=
    marker_and_return_trace vimage vrun vpc (fun i lo hi => stops i (by omega) hi) vrd vwr vsep va saved
  refine ⟨_,t,Replay.append (Replay.append run run2) run3,by simp only [writeEvents,feq,meq,llen,u23,vslot,vctx,vstack,List.cons_append,List.nil_append],?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [markerEq,vstack] using tpc
  · simpa only [vstack] using tsp
  · exact tm.trans markerEq
  · exact ts.trans (vs.trans us)
  · exact tx0.trans vslot
  · simpa only [markerEq,vstack] using fp
  · simpa only [markerEq,vstack] using r19
  · simpa only [markerEq,vstack] using r20
  · simpa only [markerEq,vstack] using r21
  · simpa only [markerEq,vstack] using r22
  · simpa only [markerEq,vstack] using r23
  · simpa only [markerEq,vstack] using r24
  · simpa only [markerEq,vstack] using r25
  · simpa only [markerEq,vstack] using r26
  · simpa only [markerEq,vstack] using r27
  · simpa only [markerEq,vstack] using r28

theorem write_return_public_trace {base stop : Address} {a b : State}
    (ha : WriteReady base stop a) (hb : WriteReady base stop b)
    (ra : a.status = .Running) (rb : b.status = .Running)
    (pa : a.pc = sitePC base (43 : Site)) (pb : b.pc = sitePC base (43 : Site))
    (key0 : a.readReg64 (.gpr 21) = b.readReg64 (.gpr 21))
    (key1 : a.readReg64 (.gpr 22) = b.readReg64 (.gpr 22))
    (slot : a.readReg64 (.gpr 23) = b.readReg64 (.gpr 23))
    (ctx : a.readReg64 (.gpr 28) = b.readReg64 (.gpr 28)) (sp : a.sp = b.sp) :
    ∃ trace ta tb, Replay base stop a trace ta ∧ Replay base stop b trace tb ∧
      ta.pc = (finalWriteMem a).read64 (a.sp+8#64) ∧
      tb.pc = (finalWriteMem b).read64 (b.sp+8#64) ∧
      ta.readReg64 .x0 = tb.readReg64 .x0 := by
  obtain ⟨aSecond,aCounter,aClock,aMarker,aSaved⟩ := write_stage_loans a ha.rd2 ha.rd3 ha.wr2 ha.wr3 ha.counter ha.clock ha.marker ha.saved
  obtain ⟨bSecond,bCounter,bClock,bMarker,bSaved⟩ := write_stage_loans b hb.rd2 hb.rd3 hb.wr2 hb.wr3 hb.counter hb.clock hb.marker hb.saved
  obtain ⟨trace,ta,run,eq,tpc,_,_,_,tx0,_⟩ := keys_counter_marker_return_trace ha.loaded ra pa ha.stops ha.rd0 ha.rd1 ha.wr0 ha.wr1 aSecond aCounter aClock aMarker ha.separate ha.aligned aSaved
  obtain ⟨other,tb,run2,eq2,upc,_,_,_,ux0,_⟩ := keys_counter_marker_return_trace hb.loaded rb pb hb.stops hb.rd0 hb.rd1 hb.wr0 hb.wr1 bSecond bCounter bClock bMarker hb.separate hb.aligned bSaved
  have same : trace = other := by rw [eq,eq2,writeEvents,writeEvents,key0,key1,slot,ctx,sp]
  refine ⟨trace,ta,tb,run,?_,tpc,upc,?_⟩
  · rw [same]; exact run2
  · exact tx0.trans (slot.trans ux0.symm)

end Discv5.SessionPut.ARM64
