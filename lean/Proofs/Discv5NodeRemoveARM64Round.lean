import Proofs.Discv5NodeRemoveARM64Memory

namespace Discv5.Model.NodeRemove.ARM64

open Arm64
open Discv5.Model.Closer.ARM64 (compareFlags compare_carry compare_zero)
open Discv5.Baseline (Address)
open Discv5.Reference.NodeCount (slotAddress resultAddress slots)
open Discv5.Reference.NodeRemove (update qualifies)

structure RoundRegs (s : State) (table : Address) (bucket : BitVec 8) (i : Nat)
    (best : Option Nat) : Prop where
  index : s.readReg64 (.gpr 10) = slotAddress table i
  remaining : s.readReg64 (.gpr 11) = BitVec.ofNat 64 (slots - i)
  selected : s.readReg64 (.gpr 12) = resultAddress table best
  bucketReg : s.readReg64 (.gpr 4) = bucket.zeroExtend 64

def noAccess (base : Address) (sites : List (Fin 32)) : List Observation :=
  sites.map (fun site => (sitePC base site, none))

def scanBodyTrace (base table : Address) (data : Nat → Discv5.Reference.NodeCount.Slot)
    (bucket : BitVec 8) (i : Nat) (best : Option Nat) : List Observation :=
  let slot := data i
  let here := slotAddress table i
  [(sitePC base 9, some (.read (here + 104) 1))] ++
  noAccess base [10, 11] ++
  (if slot.marker = 2#8 then
    [(sitePC base 12, some (.read (here + 105) 1))] ++
    noAccess base [13, 14] ++
    (if slot.bucket = bucket then
      noAccess base [15] ++
      (match best with
        | none => noAccess base [20]
        | some old =>
          [(sitePC base 16, some (.read (here + 120) 8)),
           (sitePC base 17, some (.read (slotAddress table old + 120) 8))] ++
          noAccess base (if slot.added.ult (data old).added then [18, 19] else [18, 19, 20]))
     else [])
   else [])

set_option maxHeartbeats 3000000 in
theorem scan_body {base table : Address} {bucket : BitVec 8} {i : Nat}
    {best : Option Nat} {s : State}
    (start : Cursor base 9 s) (regs : RoundRegs s table bucket i best)
    (markerPermit : s.mem.canRead (slotAddress table i + 104#64) 1 = true)
    (bucketPermit : s.mem.canRead (slotAddress table i + 105#64) 1 = true)
    (addedPermit : s.mem.canRead (slotAddress table i + 120#64) 8 = true)
    (oldPermit : ∀ old, best = some old → s.mem.canRead (slotAddress table old + 120#64) 8 = true)
    (oldNonzero : ∀ old, best = some old → slotAddress table old ≠ 0#64) :
    let data := slotAt s.mem table
    ∃ t, FramedReplay base s (scanBodyTrace base table data bucket i best) t ∧
      Cursor base 21 t ∧ t.mem = s.mem ∧ RoundRegs t table bucket i (update data bucket best i) := by
  let here := slotAddress table i
  let data := slotAt s.mem table
  let u := writeAt s 9 ((data i).marker.zeroExtend 64) (sitePC base 10)
  have h9 : FramedReplay base s [(sitePC base 9, some (Access.read (here + 104#64) 1))] u ∧
      Cursor base 10 u := by
    simpa only [regs.index] using site9 start (regs.index ▸ markerPermit)
  have h10 := site10 h9.2
  let v := (u.setPState (compare32 (u.readReg64 (.gpr 9)) 2#64)).setPC (sitePC base 11)
  have guard11 : v.pstate.z = decide ((data i).marker = 2#8) := by
    change (compare32 (u.readReg64 (.gpr 9)) 2#64).z = _
    rw [write_same s 9 _ _ (by decide)]
    rw [compare32_zero]
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using byte_match ((data i).marker) 2)
  have h11 := site11 h10.2
  change FramedReplay base v [(sitePC base 11, none)]
      (v.setPC (sitePC base (if !v.pstate.z then 21 else 12))) ∧
    Cursor base (if !v.pstate.z then 21 else 12)
      (v.setPC (sitePC base (if !v.pstate.z then 21 else 12))) at h11
  by_cases markerMatch : (data i).marker = 2#8
  · simp only [guard11, markerMatch, decide_true, Bool.not_true, Bool.false_eq_true, if_false] at h11
    let w := v.setPC (sitePC base 12)
    have w10 : w.readReg64 (.gpr 10) = here :=
      (write_other s 9 10 ((data i).marker.zeroExtend 64) (sitePC base 10) (by decide)).trans regs.index
    have wm : w.mem = s.mem := write_mem s 9 ((data i).marker.zeroExtend 64) (sitePC base 10)
    let x := writeAt w 9 ((data i).bucket.zeroExtend 64) (sitePC base 13)
    have h12 : FramedReplay base w [(sitePC base 12, some (Access.read (here + 105#64) 1))] x ∧
        Cursor base 13 x := by
      have ws : Cursor base 12 w := h11.2
      simpa only [w10, wm] using site12 ws (by simpa only [w10, wm] using bucketPermit)
    have h13 := site13 h12.2
    let y := (x.setPState (compare32 (x.readReg64 (.gpr 9)) (x.readReg64 (.gpr 4)))).setPC
      (sitePC base 14)
    have guard14 : y.pstate.z = decide ((data i).bucket = bucket) := by
      change (compare32 (x.readReg64 (.gpr 9)) (x.readReg64 (.gpr 4))).z = _
      rw [write_same w 9 _ _ (by decide), write_other w 9 4 _ _ (by decide)]
      have w4 : w.readReg64 (.gpr 4) = bucket.zeroExtend 64 :=
        (write_other s 9 4 ((data i).marker.zeroExtend 64) (sitePC base 10) (by decide)).trans regs.bucketReg
      rw [w4]
      rw [compare32_zero]
      exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using byte_match ((data i).bucket) bucket)
    have h14 := site14 h13.2
    change FramedReplay base y [(sitePC base 14, none)]
        (y.setPC (sitePC base (if !y.pstate.z then 21 else 15))) ∧
      Cursor base (if !y.pstate.z then 21 else 15)
        (y.setPC (sitePC base (if !y.pstate.z then 21 else 15))) at h14
    by_cases bucketMatch : (data i).bucket = bucket
    · simp only [guard14, bucketMatch, decide_true, Bool.not_true, Bool.false_eq_true, if_false] at h14
      let z := y.setPC (sitePC base 15)
      have z12 : z.readReg64 (.gpr 12) = resultAddress table best := by
        simp [z, y, x, w, v, u, pc_read, flags_read, write_read]
        exact regs.selected
      have h15 := site15 h14.2
      change FramedReplay base z [(sitePC base 15, none)]
          (z.setPC (sitePC base (if z.readReg64 (.gpr 12) == 0 then 20 else 16))) ∧
        Cursor base (if z.readReg64 (.gpr 12) == 0 then 20 else 16)
          (z.setPC (sitePC base (if z.readReg64 (.gpr 12) == 0 then 20 else 16))) at h15
      cases oldFound : best with
      | none =>
        simp only [z12, oldFound, resultAddress, beq_self_eq_true, if_true] at h15
        have h20 := site20 h15.2
        refine ⟨_, ?_, h20.2, ?_, ?_⟩
        · simpa [scanBodyTrace, here, data, markerMatch, bucketMatch, noAccess] using
            h9.1.trans (h10.1.trans (h11.1.trans (h12.1.trans (h13.1.trans
              (h14.1.trans (h15.1.trans h20.1))))))
        · exact (write_mem (z.setPC (sitePC base 20)) 12 _ (sitePC base 21)).trans ((write_mem w 9 ((data i).bucket.zeroExtend 64) (sitePC base 13)).trans wm)
        · constructor <;>
            simp [update, qualifies, data, markerMatch, bucketMatch, resultAddress,
              z, y, x, w, v, u, pc_read, flags_read, write_read] <;>
            first | exact regs.index | exact regs.remaining | exact regs.bucketReg
      | some old =>
        have nz := oldNonzero old oldFound
        simp only [z12, oldFound, resultAddress] at h15
        have branch : (slotAddress table old == (0 : Address)) = false := beq_false_of_ne nz
        rw [branch] at h15
        simp only [Bool.false_eq_true, if_false] at h15
        let a := z.setPC (sitePC base 16)
        have ag10 : a.readReg64 (.gpr 10) = here := by
          simp [a, z, y, x, w, v, u, pc_read, flags_read, write_read]
          exact regs.index
        have am : a.mem = s.mem := (write_mem w 9 ((data i).bucket.zeroExtend 64) (sitePC base 13)).trans wm
        let b := writeAt a 9 (data i).added (sitePC base 17)
        have h16 : FramedReplay base a [(sitePC base 16, some (Access.read (here + 120#64) 8))] b ∧
            Cursor base 17 b := by
          have sa : Cursor base 16 a := h15.2
          simpa only [ag10, am] using site16 sa (by simpa only [ag10, am] using addedPermit)
        have bg12 : b.readReg64 (.gpr 12) = slotAddress table old := by
          rw [write_other a 9 12 _ _ (by decide)]
          simpa only [oldFound, resultAddress] using z12
        have bm : b.mem = s.mem := (write_mem a 9 _ _).trans am
        let c := writeAt b 13 (data old).added (sitePC base 18)
        have h17 : FramedReplay base b
            [(sitePC base 17, some (Access.read (slotAddress table old + 120#64) 8))] c ∧
            Cursor base 18 c := by
          simpa only [bg12, bm] using site17 h16.2 (by simpa only [bg12, bm] using oldPermit old oldFound)
        have h18 := site18 h17.2
        let d := (c.setPState (compareFlags (c.readReg64 (.gpr 9)) (c.readReg64 (.gpr 13)))).setPC
          (sitePC base 19)
        have guard19 : d.pstate.c = !(data i).added.ult (data old).added := by
          change (compareFlags (c.readReg64 (.gpr 9)) (c.readReg64 (.gpr 13))).c = _
          rw [write_other b 13 9 _ _ (by decide), write_same a 9 _ _ (by decide),
            write_same b 13 _ _ (by decide), compare_carry]
          exact Bool.eq_iff_iff.mpr (by simp [BitVec.ult, Nat.not_lt])
        have h19 := site19 h18.2
        change FramedReplay base d [(sitePC base 19, none)]
            (d.setPC (sitePC base (if !d.pstate.c then 21 else 20))) ∧
          Cursor base (if !d.pstate.c then 21 else 20)
            (d.setPC (sitePC base (if !d.pstate.c then 21 else 20))) at h19
        by_cases lower : (data i).added.ult (data old).added = true
        · simp only [guard19, Bool.not_not, lower, if_true] at h19
          refine ⟨_, ?_, h19.2, ?_, ?_⟩
          · simpa [scanBodyTrace, here, data, markerMatch, bucketMatch, lower, noAccess] using
              h9.1.trans (h10.1.trans (h11.1.trans (h12.1.trans (h13.1.trans (h14.1.trans
                (h15.1.trans (h16.1.trans (h17.1.trans (h18.1.trans h19.1)))))))))
          · exact (write_mem b 13 (data old).added (sitePC base 18)).trans bm
          · constructor <;>
              simp [update, qualifies, data, markerMatch, bucketMatch, lower, resultAddress,
                d, c, b, a, z, y, x, w, v, u, pc_read, flags_read, write_read] <;>
              first | exact regs.index | exact regs.remaining | exact regs.bucketReg | exact (regs.selected.trans (congrArg (resultAddress table) oldFound))
        · simp only [guard19, Bool.not_not, lower] at h19
          have h20 := site20 h19.2
          refine ⟨_, ?_, h20.2, ?_, ?_⟩
          · simpa [scanBodyTrace, here, data, markerMatch, bucketMatch, lower, noAccess] using
              h9.1.trans (h10.1.trans (h11.1.trans (h12.1.trans (h13.1.trans (h14.1.trans
                (h15.1.trans (h16.1.trans (h17.1.trans (h18.1.trans (h19.1.trans h20.1))))))))))
          · exact (write_mem (d.setPC (sitePC base 20)) 12 _ (sitePC base 21)).trans ((write_mem b 13 (data old).added (sitePC base 18)).trans bm)
          · constructor <;>
              simp [update, qualifies, data, markerMatch, bucketMatch, lower, resultAddress,
                d, c, b, a, z, y, x, w, v, u, pc_read, flags_read, write_read] <;>
              first | exact regs.index | exact regs.remaining | exact regs.bucketReg
    · simp only [guard14, bucketMatch, decide_false, Bool.not_false, if_true] at h14
      refine ⟨_, ?_, h14.2, ?_, ?_⟩
      · simpa [scanBodyTrace, here, data, markerMatch, bucketMatch, noAccess] using
          h9.1.trans (h10.1.trans (h11.1.trans (h12.1.trans (h13.1.trans h14.1))))
      · exact (write_mem w 9 ((data i).bucket.zeroExtend 64) (sitePC base 13)).trans wm
      · constructor <;>
          simp [update, qualifies, data, markerMatch, bucketMatch,
            y, x, w, v, u, pc_read, flags_read, write_read] <;>
          first | exact regs.index | exact regs.remaining | exact regs.bucketReg | exact regs.selected
  · simp only [guard11, markerMatch, decide_false, Bool.not_false, if_true] at h11
    refine ⟨_, ?_, h11.2, ?_, ?_⟩
    · simpa [scanBodyTrace, here, data, markerMatch, noAccess] using h9.1.trans (h10.1.trans h11.1)
    · exact write_mem s 9 ((data i).marker.zeroExtend 64) (sitePC base 10)
    · constructor <;>
        simp [update, qualifies, data, markerMatch, v, u, pc_read, flags_read, write_read] <;>
        first | exact regs.index | exact regs.remaining | exact regs.bucketReg | exact regs.selected

end Discv5.Model.NodeRemove.ARM64
