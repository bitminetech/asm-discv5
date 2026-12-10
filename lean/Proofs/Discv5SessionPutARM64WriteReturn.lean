import Proofs.Discv5SessionPutARM64Exit
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

def secondKeyMem (s : State) : Memory :=
  ((firstKeyMem s).write64 (s.readReg64 (.gpr 23)+88#64) ((firstKeyMem s).read64 (s.readReg64 (.gpr 22)))).write64
    (s.readReg64 (.gpr 23)+88#64+8#64) ((firstKeyMem s).read64 (s.readReg64 (.gpr 22)+8#64))
def counterMem (s : State) : Memory := (secondKeyMem s).write64 (s.readReg64 (.gpr 23)+104#64) 0#64
def finalWriteMem (s : State) : Memory := (counterMem s).write64 (s.readReg64 (.gpr 23)+64#64)
  (saturatedMarker ((counterMem s).read64 (s.readReg64 (.gpr 28)+24#64)))

theorem keys_counter_marker_return {base stop : Address} {s : State}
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
    ∃ trace t, Replay base stop s trace t ∧ t.pc = (finalWriteMem s).read64 (s.sp+8#64) ∧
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
  obtain ⟨first,u,run,upc,_,um,us,usp,u23,u28⟩ := both_key_pairs loaded running pc
    (fun i lo hi => stops i lo (by omega)) rd0 rd1 wr0 wr1 sep72 secondLoans
  have umem : u.mem = secondKeyMem s := by simpa [secondKeyMem] using um
  have im1 : ImageLoaded base (firstKeyMem s) := key_writes_image loaded sep72
  have im2 : ImageLoaded base (secondKeyMem s) := key_writes_image im1 sep88
  have uimage : ImageLoaded base u.mem := umem ▸ im2
  have urun : u.status = .Running := us.trans running
  have uwr : u.mem.canWrite (u.readReg64 (.gpr 23)+104#64) 8 = true := by simpa only [umem,u23] using counterLoan
  obtain ⟨mid,v,run2,vpc,_,vm,vs,vsp,v23,v28⟩ := counter_store uimage urun upc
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
  obtain ⟨last,t,run3,tpc,tsp,tm,ts,tx0,fp,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28⟩ :=
    marker_and_return vimage vrun vpc (fun i lo hi => stops i (by omega) hi) vrd vwr vsep va saved
  refine ⟨_,t,Replay.append (Replay.append run run2) run3,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
end Discv5.SessionPut.ARM64
