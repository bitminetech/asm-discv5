import ImportedProofs.Discv5ENRDecode.ARM64PairHeader

namespace Discv5.ENRDecode.ARM64
open Arm64 Image

set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

def dispatchAddress (base : BitVec 64) (s : State) : State :=
  ((s.writeReg64 .x10 (s.readReg64 .x22 + s.readReg64 .x10)).writeReg64 .x16
    (base + BitVec.ofNat 64 keyTableOffset)).setPC (base + 0x230)

/-- Resolve the value pointer from the original ByteList base and locate the
embedded key names with the actual PC-relative ADR displacement. -/
theorem dispatchAddress_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x228) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem) :
    Steps (program base target) s (dispatchAddress base s) := by
  let a := (s.writeReg64 .x10 (s.readReg64 .x22 + s.readReg64 .x10)).advancePC
  have wa : instruction base target 138 = some (.addSubShift .W64 .ADD .x10 .x22 .x10 .LSL 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 139 = some (.adr false .x16 0x284) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0x22c := by simp [a, pc, BitVec.add_assoc]
  have sa : Step (program base target) s a := by
    have add (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
      simp [AddWithCarry64, BitVec.truncate_eq_setWidth, BitVec.setWidth_add, BitVec.add_comm]
    simpa [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, State.readReg,
      State.writeReg, add, a] using stepLoaded (by decide) wa pc loaded live
  have sb : Step (program base target) a (dispatchAddress base s) := by
    have step := stepLoaded (by decide) wb apc loaded live
    change Step (program base target) a ((a.writeReg64 .x16 (a.pc + 0x284)).advancePC) at step
    have next : a.pc + 4#64 = base + 0x230 := by rw [apc, BitVec.add_assoc]; rfl
    have table : a.pc + 0x284 = base + BitVec.ofNat 64 keyTableOffset := by rw [apc, BitVec.add_assoc]; rfl
    have eq : (a.writeReg64 .x16 (a.pc + 0x284)).advancePC = dispatchAddress base s := by
      rw [table]
      change (a.writeReg64 .x16 (base + BitVec.ofNat 64 keyTableOffset)).setPC (a.pc + 4#64) = _
      rw [next]
      rfl
    exact eq ▸ step
  exact .step sa (.step sb (.refl _))

def dispatchGate (base : BitVec 64) (width : BitVec 64) (taken fall : BitVec 64) (s : State) : State :=
  (s.setPState (AddWithCarry64 (s.readReg64 .x15) (~~~width) true).2).setPC
    (base + if s.readReg64 .x15 = width then fall else taken)

private theorem dispatchGate_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    {site : Nat} {width : BitVec 12} {jump taken : BitVec 64}
    (bound : 4 * (site + 1) < 2 ^ 64)
    (wa : instruction base target site = some (.addSubImm .W64 .SUBS .xzr .x15 width false))
    (wb : instruction base target (site + 1) = some (.bCond .NE jump))
    (landing : BitVec.ofNat 64 (4 * (site + 1)) + jump = taken)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * site)) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem) :
    Steps (program base target) s (dispatchGate base (width.zeroExtend 64) taken
        (BitVec.ofNat 64 (4 * (site + 2))) s) := by
  let n := width.zeroExtend 64
  let a := (s.setPState (AddWithCarry64 (s.readReg64 .x15) (~~~n) true).2).advancePC
  have apc : a.pc = base + BitVec.ofNat 64 (4 * (site + 1)) := by
    simp [a, State.setPState, pc, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  have sa : Step (program base target) s a := by
    simpa [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg,
      a, n, BitVec.zeroExtend] using stepLoaded (by omega) wa pc loaded live
  have zero : a.pstate.z = (s.readReg64 .x15 == n) := subZero _ _
  have sb : Step (program base target) a (dispatchGate base n taken
      (BitVec.ofNat 64 (4 * (site + 2))) s) := by
    have shape : dispatchGate base n taken (BitVec.ofNat 64 (4 * (site + 2))) s =
        a.setPC (base + if s.readReg64 .x15 = n then BitVec.ofNat 64 (4 * (site + 2)) else taken) := rfl
    rw [shape]
    have branch := stepLoaded bound wb apc loaded live
    by_cases same : s.readReg64 .x15 = n
    · have next : a.pc + 4#64 = base + BitVec.ofNat 64 (4 * (site + 2)) := by
        rw [apc, show 4 * (site + 2) = 4 * (site + 1) + 4 by omega,
          BitVec.ofNat_add, BitVec.add_assoc]
      have step : Step (program base target) a a.advancePC := by
        simpa [Program.evalInst, execInstWithSvc, ConditionHolds, zero, same] using branch
      rw [if_pos same, ← next]
      exact step
    · simpa [Program.evalInst, execInstWithSvc, ConditionHolds, zero, same, apc,
        landing, BitVec.add_assoc] using branch
  exact .step sa (.step sb (.refl _))

private theorem dispatchGateFrame (base width taken fall : BitVec 64) (s : State) :
    (dispatchGate base width taken fall s).mem = s.mem ∧
    (dispatchGate base width taken fall s).regs = s.regs ∧
    (dispatchGate base width taken fall s).sp = s.sp ∧
    (dispatchGate base width taken fall s).status = s.status :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Key lengths other than two, three, four, and nine bypass every name
load. Named widths reach only the matching native dispatch block. -/
theorem dispatchLength_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x230) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem) :
    ∃ t, Steps (program base target) s t ∧ t.mem = s.mem ∧ t.regs = s.regs ∧ t.sp = s.sp ∧
      t.status = .Running ∧ t.pc =
        (base + if s.readReg64 .x15 = 2#64 then 0x238 else if s.readReg64 .x15 = 3#64 then 0x29c else
          if s.readReg64 .x15 = 4#64 then 0x320 else if s.readReg64 .x15 = 9#64 then 0x370 else 0x3b0) := by
  let a := dispatchGate base 2 0x294 0x238 s
  let b := dispatchGate base 3 0x318 0x29c a
  let c := dispatchGate base 4 0x368 0x320 b
  let d := dispatchGate base 9 0x3b0 0x370 c
  have sa : Steps (program base target) s a := by
    apply dispatchGate_steps (site := 140) (width := 2) (jump := 0x60) (taken := 0x294)
      (by decide) ?_ ?_ (by decide) pc live loaded
    · rw [fixedInstruction (by decide)]; decide +kernel
    · rw [fixedInstruction (by decide)]; decide +kernel
  obtain ⟨am, ar, asp, alive⟩ := dispatchGateFrame base 2 0x294 0x238 s
  by_cases two : s.readReg64 .x15 = 2#64
  · refine ⟨a, sa, rfl, rfl, rfl, live, ?_⟩
    change base + (if s.readReg64 .x15 = 2#64 then 0x238 else 0x294) = _
    simp only [if_pos two]
  · have apc : a.pc = base + 0x294 := by
      change base + (if s.readReg64 .x15 = 2#64 then 0x238 else 0x294) = _
      rw [if_neg two]
    have sb : Steps (program base target) a b := by
      apply dispatchGate_steps (site := 165) (width := 3) (jump := 0x80) (taken := 0x318)
        (by decide) ?_ ?_ (by decide) apc live loaded
      · rw [fixedInstruction (by decide)]; decide +kernel
      · rw [fixedInstruction (by decide)]; decide +kernel
    obtain ⟨bm, br, bsp, blive⟩ := dispatchGateFrame base 3 0x318 0x29c a
    by_cases three : s.readReg64 .x15 = 3#64
    · refine ⟨b, appendSteps sa sb, rfl, rfl, rfl, live, ?_⟩
      change base + (if s.readReg64 .x15 = 3#64 then 0x29c else 0x318) = _
      simp only [if_neg two, if_pos three]
    · have bpc : b.pc = base + 0x318 := by
        change base + (if s.readReg64 .x15 = 3#64 then 0x29c else 0x318) = _
        rw [if_neg three]
      have sc : Steps (program base target) b c := by
        apply dispatchGate_steps (site := 198) (width := 4) (jump := 0x4c) (taken := 0x368)
          (by decide) ?_ ?_ (by decide) bpc live loaded
        · rw [fixedInstruction (by decide)]; decide +kernel
        · rw [fixedInstruction (by decide)]; decide +kernel
      obtain ⟨cm, cr, csp, clive⟩ := dispatchGateFrame base 4 0x368 0x320 b
      by_cases four : s.readReg64 .x15 = 4#64
      · refine ⟨c, appendSteps (appendSteps sa sb) sc, rfl, rfl, rfl, live, ?_⟩
        change base + (if s.readReg64 .x15 = 4#64 then 0x320 else 0x368) = _
        simp only [if_neg two, if_neg three, if_pos four]
      · have cpc : c.pc = base + 0x368 := by
          change base + (if s.readReg64 .x15 = 4#64 then 0x320 else 0x368) = _
          rw [if_neg four]
        have sd : Steps (program base target) c d := by
          apply dispatchGate_steps (site := 218) (width := 9) (jump := 0x44) (taken := 0x3b0)
            (by decide) ?_ ?_ (by decide) cpc live loaded
          · rw [fixedInstruction (by decide)]; decide +kernel
          · rw [fixedInstruction (by decide)]; decide +kernel
        obtain ⟨dm, dr, dsp, dlive⟩ := dispatchGateFrame base 9 0x3b0 0x370 c
        have ab : Steps (program base target) s b := appendSteps sa sb
        have abc : Steps (program base target) s c := appendSteps ab sc
        have abcd : Steps (program base target) s d := appendSteps abc sd
        refine ⟨d, abcd, dm.trans (cm.trans (bm.trans am)), dr.trans (cr.trans (br.trans ar)),
          dsp.trans (csp.trans (bsp.trans asp)), dlive.trans (clive.trans (blive.trans (alive.trans live))), ?_⟩
        change base + (if s.readReg64 .x15 = 9#64 then 0x370 else 0x3b0) = _
        simp only [if_neg two, if_neg three, if_neg four]

end Discv5.ENRDecode.ARM64
