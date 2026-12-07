import Proofs.Discv5NodeCountRISCV64Step
import Proofs.Discv5NodeCount

namespace Discv5.Model.NodeCount.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.Reference.NodeCount
open Discv5.LoadBE.RISCV64 (Machine Site)

set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

structure RoundRegs (s : Machine) (root bucket kind : Address) (i : Nat) (acc : Result) : Prop where
  index : s.regs.get? .x6 = some (slotAddress root i)
  remaining : s.regs.get? .x7 = some (BitVec.ofNat 64 (slots - i))
  tally : s.regs.get? .x10 = some (BitVec.ofNat 64 acc.count)
  free : s.regs.get? .x28 = some (resultAddress root acc.free)
  oldest : s.regs.get? .x29 = some (resultAddress root acc.oldest)
  bucketReg : s.regs.get? .x11 = some bucket
  kindReg : s.regs.get? .x12 = some kind

def noReads (base : Address) (sites : List (Fin 28)) : List Observation :=
  sites.map (fun site => observationAt base (siteAt site) none)

def scanBodyTrace (base root : Address) (data : Nat → Slot)
    (bucket kind : Address) (i : Nat) (acc : Result) : List Observation :=
  let slot := data i
  let here := slotAddress root i
  [observationAt base (siteAt 8) (some (here + 104, 1))] ++ noReads base [9] ++
  (if slot.marker = 0#8 then
    noReads base (if acc.free.isSome then [10] else [10, 11, 12])
  else
    noReads base [13] ++
    (if slot.marker.zeroExtend 64 = kind then
      [observationAt base (siteAt 14) (some (here + 105, 1))] ++ noReads base [15] ++
      (if slot.bucket.zeroExtend 64 = bucket then
        noReads base [16, 17] ++
        (match acc.oldest with
         | none => noReads base [21]
         | some old =>
            [observationAt base (siteAt 18) (some (here + 120, 8)),
             observationAt base (siteAt 19) (some (slotAddress root old + 120, 8))] ++
              noReads base (if slot.added.ult (data old).added then [20, 21] else [20]))
      else [])
    else []))

private theorem marker_zero (a : BitVec 8) : a.zeroExtend 64 = 0#64 ↔ a = 0#8 := by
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

set_option linter.unusedSimpArgs false in
theorem scan_body {mapping : LinuxMapping} {initial s : Machine} {base root bucket kind : Address}
    {context table : Region} {i : Nat} {acc : Result}
    (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 8 s) (regs : RoundRegs s root bucket kind i acc)
    (markerPermit : authorizes context table (slotAddress root i + 104#64) 1)
    (bucketPermit : authorizes context table (slotAddress root i + 105#64) 1)
    (addedPermit : authorizes context table (slotAddress root i + 120#64) 8)
    (addedAligned : (slotAddress root i + 120#64).toNat % 8 = 0)
    (oldPermit : ∀ j, acc.oldest = some j →
      authorizes context table (slotAddress root j + 120#64) 8 ∧
        (slotAddress root j + 120#64).toNat % 8 = 0)
    (freeNonzero : ∀ j, acc.free = some j → slotAddress root j ≠ 0#64)
    (oldNonzero : ∀ j, acc.oldest = some j → slotAddress root j ≠ 0#64) :
    let data := slotAt mapping root
    ∃ t, FramedReplay base s (scanBodyTrace base root data bucket kind i acc) t ∧
      Cursor initial base 22 t ∧ RoundRegs t root bucket kind i (update data bucket kind acc i) := by
  dsimp only
  let data := slotAt mapping root
  let here := slotAddress root i
  change ∃ t, FramedReplay base s (scanBodyTrace base root data bucket kind i acc) t ∧
      Cursor initial base 22 t ∧ RoundRegs t root bucket kind i (update data bucket kind acc i)
  have h8 := write8 env start here regs.index markerPermit
  let t8 := writeAdvanced base 8 s .x5 ((data i).marker.zeroExtend 64)
  have t8Cursor : Cursor initial base 9 t8 := h8.2
  have markerReg : t8.regs.get? .x5 = some ((data i).marker.zeroExtend 64) :=
    written_read_next _ _ _ _ _ (by decide)
  have b9 := branch9 env t8Cursor _ markerReg
  by_cases free : (data i).marker = 0#8
  · have noBranch : ¬ ((data i).marker.zeroExtend 64 ≠ 0#64) :=
      fun distinct => distinct ((marker_zero _).2 free)
    simp only [if_neg noBranch] at b9
    let t9 := advanced base 9 t8
    have t9Cursor : Cursor initial base 10 t9 := b9.2
    have freeReg : t9.regs.get? .x28 = some (resultAddress root acc.free) := by
      simp [t9, t8, advanced_read, written_read_other]
      exact regs.free
    have b10 := branch10 env t9Cursor _ freeReg
    cases vacant : acc.free with
    | none =>
      simp only [vacant, resultAddress, not_true_eq_false, if_false] at b10
      let t10 := advanced base 10 t9
      have t10Cursor : Cursor initial base 11 t10 := b10.2
      have index : t10.regs.get? .x6 = some here := by
        simp [t10, t9, t8, advanced_read, written_read_other]
        exact regs.index
      have h11 := write11 env t10Cursor _ index
      have h12 := jump12 env h11.2
      refine ⟨_, ?_, h12.2, ?_⟩
      · simpa [scanBodyTrace, free, vacant, here, noReads] using
          h8.1.trans (b9.1.trans (b10.1.trans (h11.1.trans h12.1)))
      · constructor <;>
          simp [update, free, vacant, resultAddress, here, t10, t9, t8, written_read_next,
            written_read_other, advanced_read, branched_read] <;>
          first | exact regs.index | exact regs.remaining | exact regs.tally |
            exact regs.oldest | exact regs.bucketReg | exact regs.kindReg
    | some old =>
      have nonzero := freeNonzero old vacant
      simp only [vacant, resultAddress, if_pos nonzero] at b10
      refine ⟨_, ?_, b10.2, ?_⟩
      · simpa [scanBodyTrace, free, vacant, here, noReads] using h8.1.trans (b9.1.trans b10.1)
      · constructor <;>
          simp [update, free, vacant, resultAddress, t9, t8, written_read_next,
            written_read_other, advanced_read, branched_read] <;>
          first | exact regs.index | exact regs.remaining | exact regs.tally |
            exact regs.free.trans (congrArg (some ∘ resultAddress root) vacant) |
            exact regs.oldest | exact regs.bucketReg | exact regs.kindReg
  · have takes : (data i).marker.zeroExtend 64 ≠ 0#64 :=
      fun zero => free ((marker_zero _).1 zero)
    simp only [if_pos takes] at b9
    let t9 := branchTo base 9 t8 (sitePC base 13)
    have t9Cursor : Cursor initial base 13 t9 := b9.2
    have marker : t9.regs.get? .x5 = some ((data i).marker.zeroExtend 64) := by
      exact (branched_read base 9 t8 (sitePC base 13) .x5 (by decide) (by decide)).trans markerReg
    have kindReg : t9.regs.get? .x12 = some kind := by
      simp [t9, t8, branched_read, written_read_other]
      exact regs.kindReg
    have b13 := branch13 env t9Cursor _ marker _ kindReg
    by_cases label : (data i).marker.zeroExtend 64 = kind
    · simp only [if_neg (show ¬ ((data i).marker.zeroExtend 64 ≠ kind) from fun check => check label)] at b13
      let t13 := advanced base 13 t9
      have t13Cursor : Cursor initial base 14 t13 := b13.2
      have index : t13.regs.get? .x6 = some here := by
        simp [t13, t9, t8, advanced_read, branched_read, written_read_other]
        exact regs.index
      have h14 := write14 env t13Cursor _ index bucketPermit
      let t14 := writeAdvanced base 14 t13 .x5 ((data i).bucket.zeroExtend 64)
      have t14Cursor : Cursor initial base 15 t14 := h14.2
      have bucketData : t14.regs.get? .x5 = some ((data i).bucket.zeroExtend 64) :=
        written_read_next _ _ _ _ _ (by decide)
      have bucketReg : t14.regs.get? .x11 = some bucket := by
        simp [t14, t13, t9, t8, advanced_read, branched_read, written_read_other]
        exact regs.bucketReg
      have b15 := branch15 env t14Cursor _ bucketData _ bucketReg
      by_cases hit : (data i).bucket.zeroExtend 64 = bucket
      · simp only [if_neg (show ¬ ((data i).bucket.zeroExtend 64 ≠ bucket) from fun check => check hit)] at b15
        let t15 := advanced base 15 t14
        have t15Cursor : Cursor initial base 16 t15 := b15.2
        have tally : t15.regs.get? .x10 = some (BitVec.ofNat 64 acc.count) := by
          simp [t15, t14, t13, t9, t8, advanced_read, branched_read, written_read_other]
          exact regs.tally
        have h16 := write16 env t15Cursor _ tally
        let t16 := writeAdvanced base 16 t15 .x10 (BitVec.ofNat 64 acc.count + 1#64)
        have t16Cursor : Cursor initial base 17 t16 := h16.2
        have oldReg : t16.regs.get? .x29 = some (resultAddress root acc.oldest) := by
          simp [t16, t15, t14, t13, t9, t8, advanced_read, branched_read, written_read_other]
          exact regs.oldest
        have b17 := branch17 env t16Cursor _ oldReg
        have qualifies : Discv5.Reference.NodeCount.qualifies bucket kind (data i) = true := by
          simp [Discv5.Reference.NodeCount.qualifies, free, label, hit]
        have increment : BitVec.ofNat 64 acc.count + 1#64 = BitVec.ofNat 64 (acc.count + 1) :=
          (BitVec.ofNat_add acc.count 1).symm
        cases older : acc.oldest with
        | none =>
          simp only [older, resultAddress, if_true] at b17
          let t17 := branchTo base 17 t16 (sitePC base 21)
          have t17Cursor : Cursor initial base 21 t17 := b17.2
          have index : t17.regs.get? .x6 = some here := by
            simp [t17, t16, t15, t14, t13, t9, t8, advanced_read, branched_read, written_read_other]
            exact regs.index
          have h21 := write21 env t17Cursor _ index
          refine ⟨_, ?_, h21.2, ?_⟩
          · simpa [scanBodyTrace, free, label, hit, older, here, noReads] using
              h8.1.trans (b9.1.trans (b13.1.trans (h14.1.trans (b15.1.trans
                (h16.1.trans (b17.1.trans h21.1))))))
          · constructor <;>
              simp [update, free, qualifies, older, resultAddress, increment, t17, t16, t15, t14, t13, t9,
                t8, written_read_next, written_read_other, advanced_read, branched_read] <;>
              first | rfl | exact regs.index | exact regs.remaining | exact regs.free |
                exact regs.bucketReg | exact regs.kindReg
        | some old =>
          have nonzero := oldNonzero old older
          simp only [older, resultAddress, nonzero, if_false] at b17
          let t17 := advanced base 17 t16
          have t17Cursor : Cursor initial base 18 t17 := b17.2
          have index : t17.regs.get? .x6 = some here := by
            simp [t17, t16, t15, t14, t13, t9, t8, advanced_read, branched_read, written_read_other]
            exact regs.index
          have h18 := write18 env t17Cursor _ index addedPermit addedAligned
          let t18 := writeAdvanced base 18 t17 .x5 (data i).added
          have t18Cursor : Cursor initial base 19 t18 := h18.2
          have oldKnown : t18.regs.get? .x29 = some (slotAddress root old) := by
            simp [t18, t17, written_read_other, advanced_read]
            exact oldReg.trans (congrArg (some ∘ resultAddress root) older)
          obtain ⟨oldRead, oldAligned⟩ := oldPermit old older
          have h19 := write19 env t18Cursor _ oldKnown oldRead oldAligned
          let t19 := writeAdvanced base 19 t18 .x30 (data old).added
          have t19Cursor : Cursor initial base 20 t19 := h19.2
          have newValue : t19.regs.get? .x5 = some (data i).added := by
            simp [t19, t18, written_read_other, written_read_next]
          have oldValue : t19.regs.get? .x30 = some (data old).added :=
            written_read_next _ _ _ _ _ (by decide)
          have b20 := branch20 env t19Cursor _ newValue _ oldValue
          by_cases improves : (data i).added.toNat < (data old).added.toNat
          · have carry : ¬ (data old).added.toNat ≤ (data i).added.toNat := by omega
            have choose : (data i).added.ult (data old).added = true := by simp [BitVec.ult, improves]
            simp only [carry, if_false] at b20
            let t20 := advanced base 20 t19
            have t20Cursor : Cursor initial base 21 t20 := b20.2
            have index' : t20.regs.get? .x6 = some here := by
              simp [t20, t19, t18, advanced_read, written_read_other]
              exact index
            have h21 := write21 env t20Cursor _ index'
            refine ⟨_, ?_, h21.2, ?_⟩
            · simpa [scanBodyTrace, free, label, hit, older, choose, here, noReads] using
                h8.1.trans (b9.1.trans (b13.1.trans (h14.1.trans (b15.1.trans
                  (h16.1.trans (b17.1.trans (h18.1.trans (h19.1.trans (b20.1.trans h21.1)))))))))
            · constructor <;>
                simp [update, free, qualifies, older, choose, resultAddress, increment, t20, t19,
                  t18, t17, t16, t15, t14, t13, t9, t8, written_read_next, written_read_other,
                  advanced_read, branched_read] <;>
                first | rfl | exact regs.index | exact regs.remaining | exact regs.free |
                  exact regs.bucketReg | exact regs.kindReg
          · have carry : (data old).added.toNat ≤ (data i).added.toNat := by omega
            have choose : (data i).added.ult (data old).added = false := by simp [BitVec.ult, improves]
            simp only [carry, if_true] at b20
            refine ⟨_, ?_, b20.2, ?_⟩
            · simpa [scanBodyTrace, free, label, hit, older, choose, here, noReads] using
                h8.1.trans (b9.1.trans (b13.1.trans (h14.1.trans (b15.1.trans
                  (h16.1.trans (b17.1.trans (h18.1.trans (h19.1.trans b20.1))))))))
            · constructor <;>
                simp [update, free, qualifies, older, choose, resultAddress, increment, t19,
                  t18, t17, t16, t15, t14, t13, t9, t8, written_read_next, written_read_other,
                  advanced_read, branched_read] <;>
                first | rfl | exact regs.index | exact regs.remaining | exact regs.free |
                  exact regs.oldest.trans (congrArg (some ∘ resultAddress root) older) |
                  exact regs.bucketReg | exact regs.kindReg
      · simp only [if_pos hit] at b15
        refine ⟨_, ?_, b15.2, ?_⟩
        · simpa [scanBodyTrace, free, label, hit, here, noReads] using
            h8.1.trans (b9.1.trans (b13.1.trans (h14.1.trans b15.1)))
        · constructor <;>
            simp [update, qualifies, free, label, hit, t14, t13, t9, t8, written_read_next,
              written_read_other, advanced_read, branched_read] <;>
            first | exact regs.index | exact regs.remaining | exact regs.tally |
              exact regs.free | exact regs.oldest | exact regs.bucketReg | exact regs.kindReg
    · simp only [if_pos label] at b13
      refine ⟨_, ?_, b13.2, ?_⟩
      · simpa [scanBodyTrace, free, label, here, noReads] using h8.1.trans (b9.1.trans b13.1)
      · constructor <;>
          simp [update, qualifies, free, label, t9, t8, written_read_next, written_read_other,
            advanced_read, branched_read] <;>
          first | exact regs.index | exact regs.remaining | exact regs.tally |
            exact regs.free | exact regs.oldest | exact regs.bucketReg | exact regs.kindReg

end Discv5.Model.NodeCount.RISCV64
