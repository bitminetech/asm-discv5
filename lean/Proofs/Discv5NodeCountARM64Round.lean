import Proofs.Discv5NodeCountARM64Step
import Proofs.Discv5NodeCount

namespace Discv5.Model.NodeCount.ARM64

open Arm64 Discv5.Baseline Discv5.Reference.NodeCount
open Discv5.Model.Closer.ARM64 (compareFlags compare_zero compare_carry)

theorem pc_read (s : State) (pc : Address) (reg : BitVec 5) :
    (s.setPC pc).readReg64 (.gpr reg) = s.readReg64 (.gpr reg) := rfl

theorem flags_read (s : State) (flags : PState) (reg : BitVec 5) :
    (s.setPState flags).readReg64 (.gpr reg) = s.readReg64 (.gpr reg) := rfl

theorem write_read (s : State) (dst reg : BitVec 5) (value pc : Address)
    (stored : dst ≠ 31#5) :
    (writeAt s dst value pc).readReg64 (.gpr reg) =
      if reg = dst then value else s.readReg64 (.gpr reg) := by
  by_cases same : reg = dst
  · subst reg
    simpa using write_same s dst value pc stored
  · simpa only [if_neg same] using write_other s dst reg value pc same

theorem write_mem (s : State) (reg : BitVec 5) (value pc : Address) :
    (writeAt s reg value pc).mem = s.mem := by
  by_cases h : reg = 31#5 <;> simp [writeAt, State.writeReg64, State.setPC, h]

theorem reg32_marker (a : BitVec 8) : ((a.zeroExtend 64).setWidth 32).zeroExtend 64 =
    a.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  have inside := a.isLt
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
  omega

theorem marker_zero (a : BitVec 8) : a.zeroExtend 64 = 0#64 ↔ a = 0#8 := by
  constructor
  · intro h
    have eq := congrArg BitVec.toNat h
    apply BitVec.eq_of_toNat_eq
    have inside := a.isLt
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at eq ⊢
    omega
  · intro h
    rw [h]
    decide

structure RoundRegs (s : State) (table bucket kind : Address) (i : Nat) (acc : Result) : Prop where
  index : s.readReg64 (.gpr 10) = slotAddress table i
  remaining : s.readReg64 (.gpr 11) = BitVec.ofNat 64 (slots - i)
  tally : s.readReg64 (.gpr 0) = BitVec.ofNat 64 acc.count
  free : s.readReg64 (.gpr 12) = resultAddress table acc.free
  oldest : s.readReg64 (.gpr 13) = resultAddress table acc.oldest
  bucketReg : s.readReg64 (.gpr 1) = bucket
  kindReg : s.readReg64 (.gpr 2) = kind

def noReads (base : Address) (sites : List (Fin 29)) : List Observation :=
  sites.map (fun site => (sitePC base site, none))

def scanBodyTrace (base table : Address) (data : Nat → Slot)
    (bucket kind : Address) (i : Nat) (acc : Result) : List Observation :=
  let slot := data i
  let here := slotAddress table i
  [(sitePC base 6, some (here + 104, 1)), (sitePC base 7, none)] ++
  (if slot.marker = 0#8 then
    noReads base (if acc.free.isSome then [8] else [8, 9, 10])
  else
    noReads base [11, 12] ++
    (if slot.marker.zeroExtend 64 = kind then
      [(sitePC base 13, some (here + 105, 1))] ++ noReads base [14, 15] ++
      (if slot.bucket.zeroExtend 64 = bucket then
        noReads base [16, 17] ++
        (match acc.oldest with
         | none => noReads base [22]
         | some old =>
            [(sitePC base 18, some (here + 120, 8)),
             (sitePC base 19, some (slotAddress table old + 120, 8))] ++
              noReads base (if slot.added.ult (data old).added then [20, 21, 22] else [20, 21]))
      else [])
    else []))

set_option maxHeartbeats 4000000 in
theorem scan_body {base table bucket kind : Address} {i : Nat} {acc : Result} {s : State}
    (start : Cursor base 6 s) (regs : RoundRegs s table bucket kind i acc)
    (markerPermit : s.mem.canRead (slotAddress table i + 104#64) 1 = true)
    (bucketPermit : s.mem.canRead (slotAddress table i + 105#64) 1 = true)
    (addedPermit : s.mem.canRead (slotAddress table i + 120#64) 8 = true)
    (oldPermit : ∀ old, acc.oldest = some old →
      s.mem.canRead (slotAddress table old + 120#64) 8 = true)
    (freeNonzero : ∀ old, acc.free = some old → slotAddress table old ≠ 0#64)
    (oldNonzero : ∀ old, acc.oldest = some old → slotAddress table old ≠ 0#64) :
    let data := slotAt s.mem table
    ∃ t, FramedReplay base s (scanBodyTrace base table data bucket kind i acc) t ∧
      Cursor base 23 t ∧ RoundRegs t table bucket kind i (update data bucket kind acc i) := by
  dsimp only
  let here := slotAddress table i
  let data := slotAt s.mem table
  change ∃ t, FramedReplay base s (scanBodyTrace base table data bucket kind i acc) t ∧
      Cursor base 23 t ∧ RoundRegs t table bucket kind i (update data bucket kind acc i)
  let u := writeAt s 9 ((data i).marker.zeroExtend 64) (sitePC base 7)
  have h6 : FramedReplay base s [(sitePC base 6, some (here + 104#64, 1))] u ∧ Cursor base 7 u := by
    simpa only [regs.index] using site6 start (regs.index ▸ markerPermit)
  have guard7 : u.readReg .W32 (.gpr 9) = (data i).marker.zeroExtend 64 := by
    change ((u.readReg64 (.gpr 9)).setWidth 32).zeroExtend 64 = _
    rw [write_same s 9 _ _ (by decide), reg32_marker]
  by_cases free : (data i).marker = 0#8
  · have h7 := site7 h6.2
    simp only [guard7, marker_zero, free, if_true] at h7
    have h8 := site8 h7.2
    have guard8 : (u.setPC (sitePC base 8)).readReg .W64 (.gpr 12) =
        resultAddress table acc.free := by
      change (u.setPC (sitePC base 8)).readReg64 (.gpr 12) = _
      rw [pc_read, write_other s 9 12 _ _ (by decide), regs.free]
    cases first : acc.free with
    | none =>
      rw [guard8, first] at h8
      simp only [resultAddress] at h8
      have h9 := site9 h8.2
      have h10 := site10 h9.2
      refine ⟨_, ?_, h10.2, ?_⟩
      · simpa [scanBodyTrace, here, free, first, noReads] using
          h6.1.trans (h7.1.trans (h8.1.trans (h9.1.trans h10.1)))
      · constructor <;>
          simp [update, free, first, resultAddress, u, pc_read, write_read] <;>
          first | exact regs.index | exact regs.remaining | exact regs.tally |
            exact regs.oldest | exact regs.bucketReg | exact regs.kindReg
    | some old =>
      have pointerNonzero := freeNonzero old first
      rw [guard8, first] at h8
      simp only [resultAddress, pointerNonzero, if_false] at h8
      refine ⟨_, ?_, h8.2, ?_⟩
      · simpa [scanBodyTrace, here, free, first, noReads] using h6.1.trans (h7.1.trans h8.1)
      · constructor <;>
          simp [update, free, first, resultAddress, u, pc_read, write_read] <;>
          first | exact regs.index | exact regs.remaining | exact regs.tally |
            exact regs.free.trans (congrArg (resultAddress table) first) |
            exact regs.oldest | exact regs.bucketReg | exact regs.kindReg
  · have h7 := site7 h6.2
    simp only [guard7, marker_zero, free, if_false] at h7
    let v := u.setPC (sitePC base 11)
    have vg9 : v.readReg64 (.gpr 9) = (data i).marker.zeroExtend 64 :=
      write_same s 9 _ _ (by decide)
    have vg2 : v.readReg64 (.gpr 2) = kind :=
      (write_other s 9 2 _ _ (by decide)).trans regs.kindReg
    have h11 := site11 h7.2
    let q := (v.setPState (compareFlags (v.readReg64 (.gpr 9)) (v.readReg64 (.gpr 2)))).setPC
      (sitePC base 12)
    have guard12 : q.pstate.z = decide ((data i).marker.zeroExtend 64 = kind) := by
      change (compareFlags (v.readReg64 (.gpr 9)) (v.readReg64 (.gpr 2))).z = _
      rw [compare_zero, vg9, vg2]
    have h12 := site12 h11.2
    change FramedReplay base q [(sitePC base 12, none)]
      (q.setPC (sitePC base (if !q.pstate.z then 23 else 13))) ∧
      Cursor base (if !q.pstate.z then 23 else 13)
        (q.setPC (sitePC base (if !q.pstate.z then 23 else 13))) at h12
    by_cases kindMatch : (data i).marker.zeroExtend 64 = kind
    · simp only [guard12, kindMatch, decide_true, Bool.not_true, Bool.false_eq_true,
        if_false] at h12
      let w := q.setPC (sitePC base 13)
      have wg10 : w.readReg64 (.gpr 10) = here :=
        (write_other s 9 10 ((data i).marker.zeroExtend 64) (sitePC base 7) (by decide)).trans regs.index
      have wm : w.mem = s.mem := write_mem s 9 ((data i).marker.zeroExtend 64) (sitePC base 7)
      have wstart : Cursor base 13 w := h12.2
      have h13 := site13 wstart (by simpa only [wg10, wm] using bucketPermit)
      let y := writeAt w 9 ((data i).bucket.zeroExtend 64) (sitePC base 14)
      have h13' : FramedReplay base w [(sitePC base 13, some (here + 105#64, 1))] y ∧
          Cursor base 14 y := by
        simpa only [wg10, wm] using h13
      have yg9 : y.readReg64 (.gpr 9) = (data i).bucket.zeroExtend 64 :=
        write_same w 9 _ _ (by decide)
      have yg1 : y.readReg64 (.gpr 1) = bucket :=
        (write_other w 9 1 _ _ (by decide)).trans
          ((write_other s 9 1 ((data i).marker.zeroExtend 64) (sitePC base 7) (by decide)).trans regs.bucketReg)
      have h14 := site14 h13'.2
      let z := (y.setPState (compareFlags (y.readReg64 (.gpr 9)) (y.readReg64 (.gpr 1)))).setPC
        (sitePC base 15)
      have guard15 : z.pstate.z = decide ((data i).bucket.zeroExtend 64 = bucket) := by
        change (compareFlags (y.readReg64 (.gpr 9)) (y.readReg64 (.gpr 1))).z = _
        rw [compare_zero, yg9, yg1]
      have h15 := site15 h14.2
      change FramedReplay base z [(sitePC base 15, none)]
        (z.setPC (sitePC base (if !z.pstate.z then 23 else 16))) ∧
        Cursor base (if !z.pstate.z then 23 else 16)
          (z.setPC (sitePC base (if !z.pstate.z then 23 else 16))) at h15
      by_cases bucketMatch : (data i).bucket.zeroExtend 64 = bucket
      · simp only [guard15, bucketMatch, decide_true, Bool.not_true, Bool.false_eq_true,
          if_false] at h15
        let a := z.setPC (sitePC base 16)
        have aStart : Cursor base 16 a := h15.2
        have h16 := site16 aStart
        let b := writeAt a 0 (a.readReg64 (.gpr 0) + 1#64) (sitePC base 17)
        have bg13 : b.readReg .W64 (.gpr 13) = resultAddress table acc.oldest := by
          change b.readReg64 (.gpr 13) = _
          simp [b, a, z, y, w, q, v, u, pc_read, flags_read, write_read]
          exact regs.oldest
        have bStart : Cursor base 17 b := h16.2
        have h17 := site17 bStart
        have validMatch : qualifies bucket kind (data i) = true := by
          simp [qualifies, free, kindMatch, bucketMatch]
        have incr : BitVec.ofNat 64 (acc.count + 1) =
            BitVec.ofNat 64 acc.count + 1#64 := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_ofNat, BitVec.toNat_add]
          omega
        cases older : acc.oldest with
        | none =>
          simp only [bg13, older, resultAddress, beq_self_eq_true, if_true] at h17
          have h22 := site22 h17.2
          refine ⟨_, ?_, h22.2, ?_⟩
          · simpa [scanBodyTrace, here, free, kindMatch, bucketMatch, older, noReads] using
              h6.1.trans (h7.1.trans (h11.1.trans (h12.1.trans (h13'.1.trans (h14.1.trans
                (h15.1.trans (h16.1.trans (h17.1.trans h22.1))))))))
          · constructor <;>
              simp [update, free, validMatch, older, resultAddress, incr, b, a, z, y, w, q, v, u,
                pc_read, flags_read, write_read] <;>
              first | exact regs.index | exact regs.remaining | exact regs.free |
                exact regs.bucketReg | exact regs.kindReg | rw [show s.readReg64 (.gpr 0#5) = _ from regs.tally]
        | some old =>
          have nonzero : slotAddress table old ≠ (0 : BitVec 64) := oldNonzero old older
          simp only [bg13, older, resultAddress, beq_iff_eq, nonzero, if_false] at h17
          let c := b.setPC (sitePC base 18)
          have cg10 : c.readReg64 (.gpr 10) = here := by
            simp [c, b, a, z, y, w, q, v, u, pc_read, flags_read, write_read]
            exact regs.index
          have cm : c.mem = s.mem := by
            change (writeAt a 0 (a.readReg64 (.gpr 0) + 1#64) (sitePC base 17)).mem = _
            rw [write_mem]
            change y.mem = _
            change (writeAt w 9 ((data i).bucket.zeroExtend 64) (sitePC base 14)).mem = _
            rw [write_mem, wm]
          have cStart : Cursor base 18 c := h17.2
          have h18 := site18 cStart (by simpa only [cg10, cm] using addedPermit)
          let d := writeAt c 9 (data i).added (sitePC base 19)
          have h18' : FramedReplay base c [(sitePC base 18, some (here + 120#64, 8))] d ∧
              Cursor base 19 d := by
            simpa only [cg10, cm] using h18
          have dg13 : d.readReg64 (.gpr 13) = slotAddress table old := by
            change (writeAt c 9 (data i).added (sitePC base 19)).readReg64 (.gpr 13) = _
            rw [write_other _ _ _ _ _ (by decide)]
            exact bg13.trans (congrArg (resultAddress table) older)
          have dm : d.mem = s.mem := (write_mem _ _ _ _).trans cm
          have h19 := site19 h18'.2 (by simpa only [dg13, dm] using oldPermit old older)
          let e := writeAt d 14 (data old).added (sitePC base 20)
          have h19' : FramedReplay base d
              [(sitePC base 19, some (slotAddress table old + 120#64, 8))] e ∧ Cursor base 20 e := by
            simpa only [dg13, dm] using h19
          have eg9 : e.readReg64 (.gpr 9) = (data i).added := by
            change (writeAt d 14 (data old).added (sitePC base 20)).readReg64 (.gpr 9) = _
            rw [write_other _ _ _ _ _ (by decide)]
            exact write_same c 9 _ _ (by decide)
          have eg14 : e.readReg64 (.gpr 14) = (data old).added :=
            write_same d 14 _ _ (by decide)
          have h20 := site20 h19'.2
          let f := (e.setPState (compareFlags (e.readReg64 (.gpr 9)) (e.readReg64 (.gpr 14)))).setPC
            (sitePC base 21)
          have guard21 : f.pstate.c = decide ((data old).added.toNat ≤ (data i).added.toNat) := by
            change (compareFlags (e.readReg64 (.gpr 9)) (e.readReg64 (.gpr 14))).c = _
            rw [compare_carry, eg9, eg14]
          have fStart : Cursor base 21 f := h20.2
          have h21 := site21 fStart
          by_cases improved : (data i).added.toNat < (data old).added.toNat
          · have carry : ¬ (data old).added.toNat ≤ (data i).added.toNat := by omega
            have choose : (data i).added.ult (data old).added = true := by
              simp [BitVec.ult, improved]
            simp only [guard21, carry, decide_false, Bool.false_eq_true, if_false] at h21
            have h22 := site22 h21.2
            refine ⟨_, ?_, h22.2, ?_⟩
            · simpa [scanBodyTrace, here, free, kindMatch, bucketMatch, older, choose, noReads] using
                h6.1.trans (h7.1.trans (h11.1.trans (h12.1.trans (h13'.1.trans (h14.1.trans
                  (h15.1.trans (h16.1.trans (h17.1.trans (h18'.1.trans (h19'.1.trans
                    (h20.1.trans (h21.1.trans h22.1))))))))))))
            · constructor <;>
                simp [update, free, validMatch, older, choose, resultAddress, incr,
                  f, e, d, c, b, a, z, y, w, q, v, u, pc_read, flags_read, write_read] <;>
                first | exact regs.index | exact regs.remaining | exact regs.free |
                  exact regs.bucketReg | exact regs.kindReg |
                  rw [show s.readReg64 (.gpr 0#5) = _ from regs.tally]
          · have carry : (data old).added.toNat ≤ (data i).added.toNat := by omega
            have choose : (data i).added.ult (data old).added = false := by
              simp [BitVec.ult, improved]
            simp only [guard21, carry, decide_true, if_true] at h21
            refine ⟨_, ?_, h21.2, ?_⟩
            · simpa [scanBodyTrace, here, free, kindMatch, bucketMatch, older, choose, noReads] using
                h6.1.trans (h7.1.trans (h11.1.trans (h12.1.trans (h13'.1.trans (h14.1.trans
                  (h15.1.trans (h16.1.trans (h17.1.trans (h18'.1.trans (h19'.1.trans
                    (h20.1.trans h21.1)))))))))))
            · constructor <;>
                simp [update, free, validMatch, older, choose, resultAddress, incr,
                  f, e, d, c, b, a, z, y, w, q, v, u, pc_read, flags_read, write_read] <;>
                first | exact regs.index | exact regs.remaining | exact regs.free |
                  exact regs.bucketReg | exact regs.kindReg |
                  exact regs.oldest.trans (congrArg (resultAddress table) older) |
                  rw [show s.readReg64 (.gpr 0#5) = _ from regs.tally]
      · simp only [guard15, bucketMatch, decide_false, Bool.not_false, if_true] at h15
        refine ⟨_, ?_, h15.2, ?_⟩
        · simpa [scanBodyTrace, here, free, kindMatch, bucketMatch, noReads] using
            h6.1.trans (h7.1.trans (h11.1.trans (h12.1.trans (h13'.1.trans (h14.1.trans h15.1)))))
        · constructor <;>
            simp [update, qualifies, free, kindMatch, bucketMatch, z, y, w, q, v, u,
              pc_read, flags_read, write_read] <;>
            first | exact regs.index | exact regs.remaining | exact regs.tally |
              exact regs.free | exact regs.oldest | exact regs.bucketReg | exact regs.kindReg
    · simp only [guard12, kindMatch, decide_false, Bool.not_false, if_true] at h12
      refine ⟨_, ?_, h12.2, ?_⟩
      · simpa [scanBodyTrace, here, free, kindMatch, noReads] using
          h6.1.trans (h7.1.trans (h11.1.trans h12.1))
      · constructor <;>
          simp [update, qualifies, free, kindMatch, q, v, u, pc_read, flags_read, write_read] <;>
          first | exact regs.index | exact regs.remaining | exact regs.tally |
            exact regs.free | exact regs.oldest | exact regs.bucketReg | exact regs.kindReg

end Discv5.Model.NodeCount.ARM64
