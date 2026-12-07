import Proofs.Discv5NodeRemoveARM64Run

namespace Discv5.Model.NodeRemove.ARM64
set_option maxRecDepth 4000
open Arm64 Discv5.Baseline
open Discv5.Reference.NodeCount (slots slotAddress resultAddress)

def prefixTrace (base : Address) (s : State) : List Observation :=
  [(sitePC base 0, some (.read (removed s + 104) 1)),
   (sitePC base 1, some (.read (removed s + 105) 1)),
   (sitePC base 2, some (.write (removed s + 104) 1))] ++ noAccess base [3, 4]

def scanStartTrace (base : Address) (s : State) : List Observation :=
  [(sitePC base 5, some (.read (scratch s + 8) 8))] ++ noAccess base [6, 7, 8]

set_option maxHeartbeats 3000000 in
theorem prologue {base : Address} {s : State} (start : Cursor base 0 s)
    (markerPermit : s.mem.canRead (removed s + 104#64) 1 = true)
    (bucketPermit : s.mem.canRead (removed s + 105#64) 1 = true)
    (clearPermit : s.mem.canWrite (removed s + 104#64) 1 = true)
    (image : ImageLoaded base (clear s)) :
    ∃ t, FramedReplay base s (prefixTrace base s) t ∧
      Cursor base (if initialMarker s = 1#8 then 5 else 31) t ∧ t.mem = clear s ∧
      t.readReg64 (.gpr 4) = (initialBucket s).zeroExtend 64 := by
  let a := writeAt s 3 ((initialMarker s).zeroExtend 64) (sitePC base 1)
  have h0 : FramedReplay base s [(sitePC base 0, some (Access.read (removed s + 104) 1))] a ∧
      Cursor base 1 a := site0 start markerPermit
  have a1 : a.readReg64 (.gpr 1) = removed s := write_other s 3 1 _ _ (by decide)
  have am : a.mem = s.mem := write_mem s 3 _ _
  let b := writeAt a 4 ((initialBucket s).zeroExtend 64) (sitePC base 2)
  have h1 : FramedReplay base a [(sitePC base 1, some (Access.read (removed s + 105) 1))] b ∧
      Cursor base 2 b := by
    simpa only [a1, am] using site1 h0.2 (by simpa only [a1, am] using bucketPermit)
  have b1 : b.readReg64 (.gpr 1) = removed s := by
    exact (write_other a 4 1 ((initialBucket s).zeroExtend 64) (sitePC base 2) (by decide)).trans a1
  have bm : b.mem = s.mem := (write_mem a 4 ((initialBucket s).zeroExtend 64) (sitePC base 2)).trans am
  let c := setMemoryAt b (clear s) (sitePC base 3)
  have h2 : FramedReplay base b [(sitePC base 2, some (Access.write (removed s + 104) 1))] c ∧
      Cursor base 3 c := by
    simpa only [b1, bm, clear] using site2 h1.2
      (by simpa only [b1, bm] using clearPermit) (by simpa only [b1, bm] using image)
  have h3 := site3 h2.2
  let d := (c.setPState (compare32 (c.readReg64 (.gpr 3)) 1#64)).setPC (sitePC base 4)
  have guard4 : d.pstate.z = decide (initialMarker s = 1#8) := by
    change (compare32 (b.readReg64 (.gpr 3)) 1#64).z = _
    rw [write_other a 4 3 _ _ (by decide), write_same s 3 _ _ (by decide), compare32_zero]
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using byte_match (initialMarker s) 1)
  have h4 := site4 h3.2
  have target : (if !d.pstate.z then (31 : Fin 32) else 5) =
      (if initialMarker s = 1#8 then 5 else 31) := by
    rw [guard4]
    by_cases h : initialMarker s = 1#8 <;> simp [h]
  change FramedReplay base d [(sitePC base 4, none)]
      (d.setPC (sitePC base (if !d.pstate.z then 31 else 5))) ∧
    Cursor base (if !d.pstate.z then 31 else 5)
      (d.setPC (sitePC base (if !d.pstate.z then 31 else 5))) at h4
  rw [target] at h4
  exact ⟨_, h0.1.trans (h1.1.trans (h2.1.trans (h3.1.trans h4.1))), h4.2,
    rfl, write_same a 4 ((initialBucket s).zeroExtend 64) (sitePC base 2) (by decide)⟩

theorem enter_scan {base table : Address} {s : State} {bucket : BitVec 8}
    (start : Cursor base 5 s)
    (stateRead : s.mem.canRead (scratch s + 8#64) 8 = true)
    (pointer : tableBase s = table)
    (bucketReg : s.readReg64 (.gpr 4) = bucket.zeroExtend 64) :
    ∃ t, FramedReplay base s (scanStartTrace base s) t ∧ Cursor base 9 t ∧
      t.mem = s.mem ∧ RoundRegs t table bucket 0 none := by
  have h5 := site5 start stateRead
  have h6 := site6 h5.2
  have h7 := site7 h6.2
  have h8 := site8 h7.2
  refine ⟨_, h5.1.trans (h6.1.trans (h7.1.trans h8.1)), h8.2, ?_, ?_⟩
  · rfl
  · constructor <;>
      simp [write_read, slotAddress, resultAddress, slots] <;>
      first | exact pointer | exact bucketReg

end Discv5.Model.NodeRemove.ARM64
