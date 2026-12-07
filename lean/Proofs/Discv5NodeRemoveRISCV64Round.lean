import Proofs.Discv5NodeRemoveRISCV64StoreStep
import Proofs.Discv5NodeRemove

namespace Discv5.Model.NodeRemove.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine Site)
open Discv5.Reference.NodeCount (Slot slotAddress slots resultAddress)
open Discv5.Reference.NodeRemove (qualifies update)

set_option maxRecDepth 20000

structure RoundRegs (s : Machine) (root : Address) (bucket : BitVec 8) (i : Nat) (best : Option Nat) : Prop where
  index : s.regs.get? .x7 = some (slotAddress root i)
  remaining : s.regs.get? .x28 = some (BitVec.ofNat 64 (slots - i))
  selected : s.regs.get? .x29 = some (resultAddress root best)
  bucketReg : s.regs.get? .x6 = some (bucket.zeroExtend 64)

def noAccess (base : Address) (sites : List (Fin 32)) : List Observation :=
  sites.map (fun site => observationAt base (siteAt site) none)

def bodyTrace (base root : Address) (data : Nat → Slot) (bucket : BitVec 8)
    (i : Nat) (best : Option Nat) : List Observation :=
  let here := slotAddress root i
  [observationAt base (siteAt 11) (some (.read (here + 104) 1))] ++ noAccess base [12, 13] ++
  (if (data i).marker = 2#8 then
    [observationAt base (siteAt 14) (some (.read (here + 105) 1))] ++ noAccess base [15] ++
    (if (data i).bucket = bucket then noAccess base [16] ++
      (match best with
       | none => noAccess base [20]
       | some old =>
         [observationAt base (siteAt 17) (some (.read (here + 120) 8)),
          observationAt base (siteAt 18) (some (.read (slotAddress root old + 120) 8))] ++
         noAccess base (if (data i).added.ult (data old).added then [19] else [19, 20]))
     else [])
   else [])

theorem byte_extend_eq (a b : BitVec 8) : a.zeroExtend 64 = b.zeroExtend 64 ↔ a = b := by
  constructor
  · intro eq
    have low := congrArg (BitVec.setWidth 8) eq
    simpa only [BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 64),
      BitVec.setWidth_eq] using low
  · exact congrArg (BitVec.zeroExtend 64)

set_option maxHeartbeats 5000000 in
set_option linter.unusedSimpArgs false in
theorem scan_body {place : Placement} {initial s : Machine} {base root : Address} {bucket : BitVec 8}
    {context table : Region} {i : Nat} {best : Option Nat}
    (env : ReplayEnvironment place initial base context table)
    (start : Cursor place table initial base 11 s) (regs : RoundRegs s root bucket i best)
    (markerPermit : authorizes context table (slotAddress root i + 104#64) 1)
    (bucketPermit : authorizes context table (slotAddress root i + 105#64) 1)
    (addedPermit : authorizes context table (slotAddress root i + 120#64) 8)
    (addedAligned : (slotAddress root i + 120#64).toNat % 8 = 0)
    (oldPermit : ∀ j, best = some j → authorizes context table (slotAddress root j + 120#64) 8 ∧
      (slotAddress root j + 120#64).toNat % 8 = 0)
    (oldNonzero : ∀ j, best = some j → slotAddress root j ≠ 0#64) :
    let data := slotAt (place.mapping s) root
    ∃ t, FramedReplay place table base s (bodyTrace base root data bucket i best) t ∧
      Cursor place table initial base 21 t ∧ t.mem = s.mem ∧ RoundRegs t root bucket i (update data bucket best i) := by
  let data := slotAt (place.mapping s) root
  let here := slotAddress root i
  have p11 := write11 env start here regs.index markerPermit
  let a := writeAdvanced base 11 s .x30 ((data i).marker.zeroExtend 64)
  have sa : Cursor place table initial base 12 a := p11.2
  have p12 := write12 env sa
  let b := writeAdvanced base 12 a .x17 2#64
  have sb : Cursor place table initial base 13 b := p12.2
  have b30 : b.regs.get? .x30 = some ((data i).marker.zeroExtend 64) := by
    simp [b, a, written_read_other, written_read_next]
  have b17 : b.regs.get? .x17 = some (2#64) := written_read_next _ _ _ _ _ (by decide)
  have p13 := branch13 env sb _ b30 _ b17
  by_cases marker : (data i).marker = 2#8
  · have same : (data i).marker.zeroExtend 64 = 2#64 := (byte_extend_eq _ (2#8)).2 marker
    simp only [same, ne_self_iff_false, if_false] at p13
    let c := advanced base 13 b
    have sc : Cursor place table initial base 14 c := p13.2
    have c7 : c.regs.get? .x7 = some here := by
      simp [c, b, a, advanced_read, written_read_other]
      exact regs.index
    have p14 := write14 env sc here c7 bucketPermit
    let d := writeAdvanced base 14 c .x30 ((data i).bucket.zeroExtend 64)
    have sd : Cursor place table initial base 15 d := p14.2
    have d30 : d.regs.get? .x30 = some ((data i).bucket.zeroExtend 64) :=
      written_read_next _ _ _ _ _ (by decide)
    have d6 : d.regs.get? .x6 = some (bucket.zeroExtend 64) := by
      simp [d, c, b, a, advanced_read, written_read_other]
      exact regs.bucketReg
    have p15 := branch15 env sd _ d30 _ d6
    by_cases label : (data i).bucket = bucket
    · have same : (data i).bucket.zeroExtend 64 = bucket.zeroExtend 64 := (byte_extend_eq _ _).2 label
      simp only [same, ne_self_iff_false, if_false] at p15
      let e := advanced base 15 d
      have se : Cursor place table initial base 16 e := p15.2
      have e29 : e.regs.get? .x29 = some (resultAddress root best) := by
        simp [e, d, c, b, a, advanced_read, written_read_other]
        exact regs.selected
      have p16 := branch16 env se _ e29
      cases found : best with
      | none =>
        simp only [found, resultAddress, if_true] at p16
        let f := branchTo base 16 e (sitePC base 20)
        have sf : Cursor place table initial base 20 f := p16.2
        have f7 : f.regs.get? .x7 = some here := by
          simp [f, e, d, c, b, a, branched_read, advanced_read, written_read_other]
          exact regs.index
        have p20 := write20 env sf here f7
        let t := writeAdvanced base 20 f .x29 here
        refine ⟨t, ?_, p20.2, rfl, ?_⟩
        · simpa [bodyTrace, data, marker, label, found, here, noAccess] using
            p11.1.trans (p12.1.trans (p13.1.trans (p14.1.trans (p15.1.trans (p16.1.trans p20.1)))))
        · constructor <;> simp [t, f, e, d, c, b, a, update, qualifies, data, marker, label,
            resultAddress, here, branched_read, advanced_read, written_read_other, written_read_next] <;>
            first | exact regs.index | exact regs.remaining | exact regs.bucketReg
      | some old =>
        have nz := oldNonzero old found
        simp only [found, resultAddress, nz, if_false] at p16
        let f := advanced base 16 e
        have sf : Cursor place table initial base 17 f := p16.2
        have f7 : f.regs.get? .x7 = some here := by
          simp [f, e, d, c, b, a, advanced_read, written_read_other]
          exact regs.index
        have p17 := write17 env sf here f7 addedPermit addedAligned
        let g := writeAdvanced base 17 f .x30 (data i).added
        have sg : Cursor place table initial base 18 g := p17.2
        have g29 : g.regs.get? .x29 = some (slotAddress root old) := by
          simp [g, f, advanced_read, written_read_other]
          exact e29.trans (congrArg (some ∘ resultAddress root) found)
        obtain ⟨oldRead, oldAligned⟩ := oldPermit old found
        have p18 := write18 env sg _ g29 oldRead oldAligned
        let h := writeAdvanced base 18 g .x31 (data old).added
        have sh : Cursor place table initial base 19 h := p18.2
        have current : h.regs.get? .x30 = some (data i).added := by
          simp [h, g, written_read_other, written_read_next]
        have previous : h.regs.get? .x31 = some (data old).added :=
          written_read_next _ _ _ _ _ (by decide)
        have p19 := branch19 env sh _ current _ previous
        by_cases younger : (data i).added.toNat < (data old).added.toNat
        · have ult : (data i).added.ult (data old).added = true := by simp [BitVec.ult, younger]
          simp only [if_pos younger] at p19
          let t := branchTo base 19 h (sitePC base 21)
          refine ⟨t, ?_, p19.2, rfl, ?_⟩
          · simpa [bodyTrace, data, marker, label, found, ult, here, noAccess] using
              p11.1.trans (p12.1.trans (p13.1.trans (p14.1.trans (p15.1.trans
                (p16.1.trans (p17.1.trans (p18.1.trans p19.1)))))))
          · constructor <;> simp [t, h, g, f, e, d, c, b, a, update, qualifies, data, marker, label,
              found, ult, resultAddress, branched_read, advanced_read, written_read_other, written_read_next] <;>
              first | exact regs.index | exact regs.remaining | exact regs.bucketReg |
                exact regs.selected.trans (congrArg (some ∘ resultAddress root) found)
        · have ult : (data i).added.ult (data old).added = false := by simp [BitVec.ult, younger]
          simp only [if_neg younger] at p19
          let k := advanced base 19 h
          have sk : Cursor place table initial base 20 k := p19.2
          have k7 : k.regs.get? .x7 = some here := by
            simp [k, h, g, f, e, d, c, b, a, advanced_read, written_read_other]
            exact regs.index
          have p20 := write20 env sk here k7
          let t := writeAdvanced base 20 k .x29 here
          refine ⟨t, ?_, p20.2, rfl, ?_⟩
          · simpa [bodyTrace, data, marker, label, found, ult, here, noAccess] using
              p11.1.trans (p12.1.trans (p13.1.trans (p14.1.trans (p15.1.trans
                (p16.1.trans (p17.1.trans (p18.1.trans (p19.1.trans p20.1))))))))
          · constructor <;> simp [t, k, h, g, f, e, d, c, b, a, update, qualifies, data, marker, label,
              found, ult, resultAddress, here, advanced_read, written_read_other, written_read_next] <;>
              first | exact regs.index | exact regs.remaining | exact regs.bucketReg
    · have diff : (data i).bucket.zeroExtend 64 ≠ bucket.zeroExtend 64 :=
        fun same => label ((byte_extend_eq _ _).1 same)
      simp only [if_pos diff] at p15
      let t := branchTo base 15 d (sitePC base 21)
      refine ⟨t, ?_, p15.2, rfl, ?_⟩
      · simpa [bodyTrace, data, marker, label, here, noAccess] using
          p11.1.trans (p12.1.trans (p13.1.trans (p14.1.trans p15.1)))
      · constructor <;> simp [t, d, c, b, a, update, qualifies, data, marker, label, branched_read,
          advanced_read, written_read_other] <;>
          first | exact regs.index | exact regs.remaining | exact regs.selected | exact regs.bucketReg
  · have diff : (data i).marker.zeroExtend 64 ≠ 2#64 := fun same =>
      marker ((byte_extend_eq _ (2#8)).1 same)
    simp only [if_pos diff] at p13
    let t := branchTo base 13 b (sitePC base 21)
    refine ⟨t, ?_, p13.2, rfl, ?_⟩
    · simpa [bodyTrace, data, marker, here, noAccess] using p11.1.trans (p12.1.trans p13.1)
    · constructor <;> simp [t, b, a, update, qualifies, data, marker, branched_read, written_read_other] <;>
        first | exact regs.index | exact regs.remaining | exact regs.selected | exact regs.bucketReg

end Discv5.Model.NodeRemove.RISCV64
