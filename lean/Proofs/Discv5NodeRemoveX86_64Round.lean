import Proofs.Discv5NodeRemoveX86_64Replay
import Proofs.Discv5NodeRemove

namespace Discv5.Model.NodeRemove.X86_64
open X86 Discv5.Baseline
open Discv5.Reference.NodeCount (Slot slotAddress resultAddress slots)
open Discv5.Reference.NodeRemove (update qualifies)

structure RoundRegs (s : Cpu) (table : Address) (bucket : BitVec 8) (i : Nat)
    (best : Option Nat) : Prop where
  index : s.regs.r8 = slotAddress table i
  remaining : s.regs.r9 = BitVec.ofNat 64 (slots - i)
  selected : s.regs.r10 = resultAddress table best
  label : s.regs.rdx = bucket.zeroExtend 64

def bodyTrace (base table : Address) (data : Nat → Slot) (bucket : BitVec 8)
    (i : Nat) (best : Option Nat) : List Observation :=
  let here := slotAddress table i
  [(sitePC base 9, some (.read (here + 104) 1))] ++ noAccess base [10] ++
  (if (data i).marker = 2#8 then
    [(sitePC base 11, some (.read (here + 105) 1))] ++ noAccess base [12, 13] ++
    (if (data i).bucket = bucket then noAccess base [14, 15] ++
      (match best with
       | none => noAccess base [19]
       | some old =>
         [(sitePC base 16, some (.read (here + 120) 8)),
          (sitePC base 17, some (.read (slotAddress table old + 120) 8))] ++
         noAccess base (if (data i).added.ult (data old).added then [18] else [18, 19]))
     else [])
   else [])

theorem zeroExt_compare (a b : BitVec 8) :
    ((a.zeroExtend 64).setWidth 32 = (b.zeroExtend 64).setWidth 32) ↔ a = b := by
  simp only [BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
  constructor
  · intro same
    apply BitVec.eq_of_toNat_eq
    have eq := congrArg BitVec.toNat same
    have aLt := a.isLt
    have bLt := b.isLt
    simp only [BitVec.toNat_setWidth] at eq
    omega
  · exact congrArg (BitVec.setWidth 32)

theorem RoundRegs.transfer {table : Address} {bucket : BitVec 8} {i : Nat}
    {best : Option Nat} {s t : Cpu} (reg : RoundRegs s table bucket i best)
    (same : t.regs = s.regs) : RoundRegs t table bucket i best :=
  ⟨(congrArg Regs.r8 same).trans reg.index, (congrArg Regs.r9 same).trans reg.remaining,
    (congrArg Regs.r10 same).trans reg.selected, (congrArg Regs.rdx same).trans reg.label⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scanBody {base table : Address} {bucket : BitVec 8} {i : Nat} {best : Option Nat} {s : Cpu}
    (start : Cursor base 9 s) (regs : RoundRegs s table bucket i best)
    (canonicalSites : ∀ site : Fin 31, canonical (sitePC base site) = true)
    (nonzero : ∀ old, best = some old → slotAddress table old ≠ 0#64) :
    let data := slotAt s.mem table
    ∃ t, FramedReplay base s (bodyTrace base table data bucket i best) t ∧
      Cursor base 20 t ∧ t.mem = s.mem ∧ RoundRegs t table bucket i (update data bucket best i) := by
  let data := slotAt s.mem table
  let a := retire 9 s
  have ea := site9 s start.live
  have p9 := start.readOrCompute (next := 10) (width := 5) ea.1 rfl
    (by simpa only [regs.index] using observe9 s)
  have zf : a.flags.zf = decide ((data i).marker = 2#8) := by
    simpa only [regs.index] using ea.2
  let b := retire 10 a
  have p10 := branch10 p9.2 canonicalSites
  change FramedReplay base a [(sitePC base 10, none)] b ∧
    Cursor base (if Cc.ne.eval a.flags then 20 else 11) b ∧
    b.regs = a.regs ∧ b.mem = a.mem at p10
  by_cases marker : (data i).marker = 2#8
  · simp only [Cc.eval, zf, marker, decide_true, Bool.not_true, Bool.false_eq_true, if_false] at p10
    have mb : b.mem = s.mem := p10.2.2.2.trans ea.1.memory
    have rb : RoundRegs b table bucket i best := (regs.transfer ea.1.registers).transfer p10.2.2.1
    have sb : Cursor base 11 b := p10.2.1
    let c := retire 11 b
    have ec := site11 b sb.live
    have obs11 : observe (instructionAt 11) b = (b.rip, some (.read (slotAddress table i + 105) 1)) := by
      simpa only [rb.index] using observe11 b
    have p11 := sb.readOrCompute (next := 12) (width := 5) ec rfl obs11
    let d := retire 12 c
    have ed := site12 c p11.2.live
    have p12 := p11.2.readOrCompute (next := 13) (width := 2) ed.1 rfl (expected := none) rfl
    have zf12 : d.flags.zf = decide ((data i).bucket = bucket) := by
      change d.flags.zf = _
      rw [ed.2, ec.registers]
      change decide (((b.mem.read (b.regs.r8 + 105)).zeroExtend 64).setWidth 32 =
        (b.regs.rdx).setWidth 32) = _
      rw [mb, rb.index, rb.label]
      exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using zeroExt_compare (data i).bucket bucket)
    let e := retire 13 d
    have p13 := branch13 p12.2 canonicalSites
    change FramedReplay base d [(sitePC base 13, none)] e ∧
      Cursor base (if Cc.ne.eval d.flags then 20 else 14) e ∧
      e.regs = d.regs ∧ e.mem = d.mem at p13
    have stepC : RoundRegs c table bucket i best := by
      constructor <;> rw [ec.registers]
      · exact rb.index
      · exact rb.remaining
      · exact rb.selected
      · exact rb.label
    have me : e.mem = s.mem := p13.2.2.2.trans (ed.1.memory.trans (ec.memory.trans mb))
    have re : RoundRegs e table bucket i best :=
      (stepC.transfer ed.1.registers).transfer p13.2.2.1
    by_cases label : (data i).bucket = bucket
    · simp only [Cc.eval, zf12, label, decide_true, Bool.not_true, Bool.false_eq_true, if_false] at p13
      let f := retire 14 e
      have ef := site14 e p13.2.1.live
      have se : Cursor base 14 e := p13.2.1
      have p14 := se.readOrCompute (next := 15) (width := 3) ef.1 rfl (expected := none) rfl
      let g := retire 15 f
      have p15 := branch15 p14.2 canonicalSites
      change FramedReplay base f [(sitePC base 15, none)] g ∧
        Cursor base (if Cc.e.eval f.flags then 19 else 16) g ∧
        g.regs = f.regs ∧ g.mem = f.mem at p15
      have mg : g.mem = s.mem := p15.2.2.2.trans (ef.1.memory.trans me)
      have rg : RoundRegs g table bucket i best := (re.transfer ef.1.registers).transfer p15.2.2.1
      have flag : f.flags.zf = decide (resultAddress table best = 0#64) := by rw [ef.2, re.selected]
      cases selected : best with
      | none =>
        simp only [Cc.eval, flag, selected, resultAddress] at p15
        have eg := site19 g p15.2.1.live
        have p19 := p15.2.1.readOrCompute (next := 20) (width := 3) eg rfl (expected := none) rfl
        refine ⟨retire 19 g, ?_, p19.2, eg.memory.trans mg, ?_⟩
        · simpa [bodyTrace, data, marker, label, noAccess] using
            p9.1.trans (p10.1.trans (p11.1.trans (p12.1.trans (p13.1.trans
              (p14.1.trans (p15.1.trans p19.1))))))
        · constructor <;> rw [eg.registers]
          · exact rg.index
          · exact rg.remaining
          · simp [update, qualifies, data, marker, label, resultAddress]
            exact rg.index
          · exact rg.label
      | some old =>
        have notZero := nonzero old selected
        simp only [Cc.eval, flag, selected, resultAddress, notZero, decide_false,
          Bool.false_eq_true, if_false] at p15
        have sg : Cursor base 16 g := p15.2.1
        let h := retire 16 g
        have eh := site16 g sg.live
        have obs16 : observe (instructionAt 16) g = (g.rip, some (.read (slotAddress table i + 120) 8)) := by
          simpa only [rg.index] using observe16 g
        have p16 := sg.readOrCompute (next := 17) (width := 4) eh rfl obs16
        have hSelected : h.regs.r10 = slotAddress table old := by
          rw [eh.registers, rg.selected, selected]
          rfl
        let j := retire 17 h
        have ej := site17 h p16.2.live
        have obs17 : observe (instructionAt 17) h =
            (h.rip, some (.read (slotAddress table old + 120) 8)) := by
          simpa only [hSelected] using observe17 h
        have p17 := p16.2.readOrCompute (next := 18) (width := 4) ej.1 rfl obs17
        have carry : j.flags.cf = (data i).added.ult (data old).added := by
          rw [ej.2, eh.registers, eh.memory]
          change (g.mem.readSize .q (g.regs.r8 + 120)).ult (g.mem.readSize .q (g.regs.r10 + 120)) = _
          rw [rg.selected, selected, rg.index, mg]
          rfl
        let k := retire 18 j
        have p18 := branch18 p17.2 canonicalSites
        change FramedReplay base j [(sitePC base 18, none)] k ∧
          Cursor base (if Cc.b.eval j.flags then 20 else 19) k ∧
          k.regs = j.regs ∧ k.mem = j.mem at p18
        have mk : k.mem = s.mem := p18.2.2.2.trans (ej.1.memory.trans (eh.memory.trans mg))
        have rh : RoundRegs h table bucket i best := by
          constructor <;> rw [eh.registers]
          · exact rg.index
          · exact rg.remaining
          · exact rg.selected
          · exact rg.label
        have rk : RoundRegs k table bucket i best :=
          (rh.transfer ej.1.registers).transfer p18.2.2.1
        by_cases younger : (data i).added.ult (data old).added = true
        · simp only [Cc.eval, carry, younger, if_true] at p18
          refine ⟨k, ?_, p18.2.1, mk, ?_⟩
          · simpa [bodyTrace, data, marker, label, younger, noAccess] using
              p9.1.trans (p10.1.trans (p11.1.trans (p12.1.trans (p13.1.trans (p14.1.trans
                (p15.1.trans (p16.1.trans (p17.1.trans p18.1))))))))
          · simpa [update, qualifies, data, marker, label, younger, selected] using rk
        · simp only [Cc.eval, carry, younger] at p18
          have ek := site19 k p18.2.1.live
          have p19 := p18.2.1.readOrCompute (next := 20) (width := 3) ek rfl (expected := none) rfl
          refine ⟨retire 19 k, ?_, p19.2, ek.memory.trans mk, ?_⟩
          · simpa [bodyTrace, data, marker, label, younger, noAccess] using
              p9.1.trans (p10.1.trans (p11.1.trans (p12.1.trans (p13.1.trans (p14.1.trans
                (p15.1.trans (p16.1.trans (p17.1.trans (p18.1.trans p19.1)))))))))
          · constructor <;> rw [ek.registers]
            · exact rk.index
            · exact rk.remaining
            · simp [update, qualifies, data, marker, label, younger, resultAddress]
              exact rk.index
            · exact rk.label
    · simp only [Cc.eval, zf12, label, decide_false, Bool.not_false, if_true] at p13
      refine ⟨e, ?_, p13.2.1, me, ?_⟩
      · simpa [bodyTrace, data, marker, label, noAccess] using
          p9.1.trans (p10.1.trans (p11.1.trans (p12.1.trans p13.1)))
      · simpa [update, qualifies, data, marker, label] using re
  · simp only [Cc.eval, zf, marker, decide_false, Bool.not_false, if_true] at p10
    refine ⟨b, ?_, p10.2.1, p10.2.2.2.trans ea.1.memory, ?_⟩
    · simpa [bodyTrace, data, marker, noAccess] using p9.1.trans p10.1
    · simpa [update, qualifies, data, marker] using (regs.transfer ea.1.registers).transfer p10.2.2.1

end Discv5.Model.NodeRemove.X86_64
