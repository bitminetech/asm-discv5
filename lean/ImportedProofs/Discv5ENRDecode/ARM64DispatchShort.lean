import ImportedProofs.Discv5ENRDecode.ARM64Dispatch
import ImportedProofs.Discv5ENRDecode.ARM64KeyTable
import Proofs.Discv5EntrySetARM64Compare

namespace Discv5.ENRDecode.ARM64
open Arm64 Image
open Discv5.EntrySet.ARM64 (flags32 flags32_zero)

set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

private theorem loadPairHalf {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    {site : Nat} {dst src : BitVec 5} {offset : BitVec 64}
    (bound : 4 * site < 2 ^ 64)
    (instr : instruction base target site =
      some (.ldr .W32 .H16 false (.gpr dst) (.Offset (.gpr src) offset)))
    (pc : s.pc = base + BitVec.ofNat 64 (4 * site)) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (read : s.mem.canRead (s.readReg64 (.gpr src) + offset) 2 = true) :
    Step (program base target) s
      (s.writeReg64 (.gpr dst) ((s.mem.read16 (s.readReg64 (.gpr src) + offset)).zeroExtend 64)).advancePC := by
  have step := stepLoaded bound instr pc loaded live
  simpa [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, State.writeReg,
    BitVec.truncate_eq_setWidth, BitVec.zeroExtend, read] using step

private theorem extendsHalfInj (a b : BitVec 16) :
    a.zeroExtend 32 = b.zeroExtend 32 ↔ a = b := by
  constructor
  · intro h
    have smallA : a.toNat < 4294967296 := by have := a.isLt; omega
    have smallB : b.toNat < 4294967296 := by have := b.isLt; omega
    apply BitVec.eq_of_toNat_eq
    simpa [BitVec.zeroExtend, Nat.mod_eq_of_lt smallA, Nat.mod_eq_of_lt smallB] using
      congrArg BitVec.toNat h
  · exact congrArg (BitVec.zeroExtend 32)

def compareDispatchHalf (base : BitVec 64) (s : State) (ptr : BitVec 5) (off jump fall : BitVec 64) :
    State :=
  let a := s.mem.read16 (s.readReg64 (.gpr ptr))
  let b := s.mem.read16 (s.readReg64 .x16 + off)
  let u := (s.writeReg64 .x9 (a.zeroExtend 64)).writeReg64 .x8 (b.zeroExtend 64)
  (u.setPState (flags32 (a.zeroExtend 32) (b.zeroExtend 32))).setPC (base + if a = b then fall else jump)

private theorem compareDispatchHalf_steps {base : BitVec 64} {target : Callee → BitVec 64}
    {s : State} {site : Nat} {ptr : BitVec 5} {off jump taken : BitVec 64}
    (bound : 4 * (site + 3) < 2 ^ 64)
    (wa : instruction base target site = some (.ldr .W32 .H16 false .x9 (.Offset (.gpr ptr) 0)))
    (wb : instruction base target (site + 1) = some (.ldr .W32 .H16 false .x8 (.Offset .x16 off)))
    (wc : instruction base target (site + 2) = some (.addSubShift .W32 .SUBS .xzr .x9 .x8 .LSL 0))
    (wd : instruction base target (site + 3) = some (.bCond .NE jump))
    (landing : BitVec.ofNat 64 (4 * (site + 3)) + jump = taken)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * site)) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (readWire : s.mem.canRead (s.readReg64 (.gpr ptr)) 2 = true)
    (readName : s.mem.canRead (s.readReg64 .x16 + off) 2 = true) :
    Steps (program base target) s (compareDispatchHalf base s ptr off taken
      (BitVec.ofNat 64 (4 * (site + 4)))) := by
  let x := s.mem.read16 (s.readReg64 (.gpr ptr))
  let y := s.mem.read16 (s.readReg64 .x16 + off)
  let a := (s.writeReg64 .x9 (x.zeroExtend 64)).advancePC
  let b := (a.writeReg64 .x8 (y.zeroExtend 64)).advancePC
  let c := (b.setPState (flags32 (x.zeroExtend 32) (y.zeroExtend 32))).advancePC
  have apc : a.pc = base + BitVec.ofNat 64 (4 * (site + 1)) := by
    simp [a, pc, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  have bpc : b.pc = base + BitVec.ofNat 64 (4 * (site + 2)) := by
    simp [b, apc, show 4 * (site + 2) = 4 * (site + 1) + 4 by omega, BitVec.ofNat_add, BitVec.add_assoc]
  have cpc : c.pc = base + BitVec.ofNat 64 (4 * (site + 3)) := by
    simp [c, bpc, State.setPState, show 4 * (site + 3) = 4 * (site + 2) + 4 by omega,
      BitVec.ofNat_add, BitVec.add_assoc]
  have sa : Step (program base target) s a := by
    have grant : s.mem.canRead (s.readReg64 (.gpr ptr) + 0#64) 2 = true := by
      simpa only [BitVec.add_zero] using readWire
    have step := loadPairHalf (by omega) wa pc live loaded grant
    change Step (program base target) s
      ((s.writeReg64 .x9 ((s.mem.read16 (s.readReg64 (.gpr ptr) + 0#64)).zeroExtend 64)).advancePC) at step
    rw [BitVec.add_zero] at step
    exact step
  have sb : Step (program base target) a b := by
    have a16 : a.readReg64 .x16 = s.readReg64 .x16 := by
      simp (config := {decide := true}) [a, Reg.x9, Reg.x16]
    have grant : a.mem.canRead (a.readReg64 .x16 + off) 2 = true := by
      rw [a16]
      exact readName
    have value : a.mem.read16 (a.readReg64 .x16 + off) = y := by
      rw [a16]
      rfl
    simpa only [b, value] using loadPairHalf (by omega) wb apc live loaded grant
  have b9 : b.readReg32 .x9 = x.zeroExtend 32 := by
    change (b.readReg64 .x9).truncate 32 = _
    simp (config := {decide := true}) [b, a, Reg.x8, Reg.x9, BitVec.truncate_eq_setWidth, BitVec.zeroExtend]
  have b8 : b.readReg32 .x8 = y.zeroExtend 32 := by
    change (b.readReg64 .x8).truncate 32 = _
    simp [b, Reg.x8, BitVec.truncate_eq_setWidth, BitVec.zeroExtend]
  have sc : Step (program base target) b c := by
    simpa [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift32, State.readReg,
      State.writeReg, State.setPState, State.writeReg64, flags32, b9, b8, c] using
      stepLoaded (by omega) wc bpc loaded live
  have zero : c.pstate.z = decide (x = y) := by
    change (flags32 _ _).z = _
    rw [flags32_zero]
    by_cases same : x = y <;> simp [(extendsHalfInj x y), same]
  have st : Step (program base target) c (compareDispatchHalf base s ptr off taken
      (BitVec.ofNat 64 (4 * (site + 4)))) := by
    have shape : compareDispatchHalf base s ptr off taken (BitVec.ofNat 64 (4 * (site + 4))) =
        c.setPC (base + if x = y then BitVec.ofNat 64 (4 * (site + 4)) else taken) := rfl
    rw [shape]
    have step := stepLoaded bound wd cpc loaded live
    by_cases same : x = y
    · have branch : Step (program base target) c c.advancePC := by
        simpa [Program.evalInst, execInstWithSvc, ConditionHolds, zero, same] using step
      have next : c.pc + 4#64 = base + BitVec.ofNat 64 (4 * (site + 4)) := by
        rw [cpc, show 4 * (site + 4) = 4 * (site + 3) + 4 by omega, BitVec.ofNat_add, BitVec.add_assoc]
      rw [if_pos same, ← next]
      exact branch
    · simpa [Program.evalInst, execInstWithSvc, ConditionHolds, zero, same, cpc,
        BitVec.add_assoc, landing] using step
  exact .step sa (.step sb (.step sc (.step st (.refl _))))

theorem dispatchIdName_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x238) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (readWire : s.mem.canRead (s.readReg64 .x14) 2 = true)
    (readName : s.mem.canRead (s.readReg64 .x16) 2 = true) :
    Steps (program base target) s (compareDispatchHalf base s 14 0 0x268 0x248) := by
  have tableRead : s.mem.canRead (s.readReg64 .x16 + 0#64) 2 = true := by simpa using readName
  apply compareDispatchHalf_steps (site := 142) (jump := 0x24)
    (by decide) ?_ ?_ ?_ ?_ (by decide) pc live loaded readWire tableRead <;>
    rw [fixedInstruction (by decide)] <;> decide +kernel

theorem dispatchIdValue_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x250) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (readWire : s.mem.canRead (s.readReg64 .x10) 2 = true)
    (readName : s.mem.canRead (s.readReg64 .x16 + 2#64) 2 = true) :
    Steps (program base target) s (compareDispatchHalf base s 10 2 0x494 0x260) := by
  apply compareDispatchHalf_steps (site := 148) (jump := 0x238)
    (by decide) ?_ ?_ ?_ ?_ (by decide) pc live loaded readWire readName <;>
    rw [fixedInstruction (by decide)] <;> decide +kernel

def idWidthGate (base : BitVec 64) (s : State) : State :=
  let width := s.readReg64 .x11
  (s.setPState (AddWithCarry64 width (~~~2#64) true).2).setPC
    (base + if width = 2 then 0x250 else 0x494)

theorem idWidthGate_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x248) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem) :
    Steps (program base target) s (idWidthGate base s) := by
  let width := s.readReg64 .x11
  let a := (s.setPState (AddWithCarry64 width (~~~2#64) true).2).advancePC
  have wa : instruction base target 146 = some (.addSubImm .W64 .SUBS .xzr .x11 2 false) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 147 = some (.bCond .NE 0x248) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0x24c := by simp [a, State.setPState, pc, BitVec.add_assoc]
  have sa : Step (program base target) s a := by
    simpa [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
      State.writeReg, a, width] using stepLoaded (by decide) wa pc loaded live
  have zero : a.pstate.z = (width == 2#64) := subZero width 2
  have st : Step (program base target) a (idWidthGate base s) := by
    have shape : idWidthGate base s = a.setPC (base + if width = 2#64 then 0x250 else 0x494) := rfl
    rw [shape]
    have step := stepLoaded (by decide) wb apc loaded live
    by_cases exactTwo : width = 2#64
    · have next : a.pc + 4#64 = base + 0x250 := by rw [apc, BitVec.add_assoc]; rfl
      simpa [Program.evalInst, execInstWithSvc, ConditionHolds, zero, exactTwo, next,
        State.advancePC] using step
    · simpa [Program.evalInst, execInstWithSvc, ConditionHolds, zero, exactTwo, apc,
        BitVec.add_assoc] using step
  exact .step sa (.step st (.refl _))

/-- Mark the successfully checked v4 identity key in the required-key mask. -/
theorem acceptId_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x260) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem) :
    Steps (program base target) s
      ((s.writeReg64 .x28 (s.readReg64 .x28 ||| 1)).setPC (base + 0x3b0)) := by
  let a := (s.writeReg64 .x28 (s.readReg64 .x28 ||| 1)).advancePC
  have wa : instruction base target 152 = some (.logicalImm .W64 .ORR .x28 .x28 1) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 153 = some (.b 0x14c) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0x264 := by simp [a, pc, BitVec.add_assoc]
  have sa : Step (program base target) s a := stepLoaded (by decide) wa pc loaded live
  have st : Step (program base target) a
      ((s.writeReg64 .x28 (s.readReg64 .x28 ||| 1)).setPC (base + 0x3b0)) := by
    have step := stepLoaded (by decide) wb apc loaded live
    have landing : a.pc + 0x14c = base + 0x3b0 := by rw [apc, BitVec.add_assoc]; rfl
    have eq : a.setPC (a.pc + 0x14c) =
        (s.writeReg64 .x28 (s.readReg64 .x28 ||| 1)).setPC (base + 0x3b0) := by
      rw [landing]
      rfl
    exact eq ▸ step
  exact .step sa (.step st (.refl _))

private theorem compareHalfPC (base : BitVec 64) (s : State) (ptr : BitVec 5)
    (off jump fall : BitVec 64) :
    (compareDispatchHalf base s ptr off jump fall).pc =
      (base + if s.mem.read16 (s.readReg64 (.gpr ptr)) = s.mem.read16 (s.readReg64 .x16 + off)
        then fall else jump) := rfl

private theorem compareHalfFrame (base : BitVec 64) (s : State) (ptr : BitVec 5)
    (off jump fall : BitVec 64) :
    let t := compareDispatchHalf base s ptr off jump fall
    t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status ∧
      ∀ r : BitVec 5, r ≠ 8#5 → r ≠ 9#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro r n8 n9
  simp [compareDispatchHalf, State.setPC, State.setPState, State.readReg64,
    State.writeReg64, RegFile.read, RegFile.write, n8, n9]

/-- Fully execute the two-byte identity branch. The native v4 mark is set
only after the exact two-byte scheme value is read and matched. Unrelated
two-byte keys reach the IPv4 check with their loaded key halfword intact. -/
theorem dispatchCheckedId {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x238) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (keys : KeyTableLoaded base s.mem)
    (table : s.readReg64 .x16 = keyTableAddress base)
    (readKey : s.mem.canRead (s.readReg64 .x14) 2 = true)
    (readValue : s.mem.read16 (s.readReg64 .x14) = 0x6469#16 →
      s.readReg64 .x11 = 2#64 → s.mem.canRead (s.readReg64 .x10) 2 = true) :
    let isId := s.mem.read16 (s.readReg64 .x14) = 0x6469#16
    let v4 := s.readReg64 .x11 = 2#64 ∧ s.mem.read16 (s.readReg64 .x10) = 0x3476#16
    ∃ t, Steps (program base target) s t ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ r : BitVec 5, r ≠ 8#5 → r ≠ 9#5 → r ≠ 28#5 →
        t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      t.pc = (base + if isId then (if v4 then 0x3b0 else 0x494) else 0x268) ∧
      t.readReg64 .x28 = (if isId ∧ v4 then s.readReg64 .x28 ||| 1 else s.readReg64 .x28) ∧
      (¬isId → t.readReg64 .x9 = (s.mem.read16 (s.readReg64 .x14)).zeroExtend 64) := by
  let isId := s.mem.read16 (s.readReg64 .x14) = 0x6469#16
  let v4 := s.readReg64 .x11 = 2#64 ∧ s.mem.read16 (s.readReg64 .x10) = 0x3476#16
  dsimp only
  let a := compareDispatchHalf base s 14 0 0x268 0x248
  have tableReadable : s.mem.canRead (s.readReg64 .x16) 2 = true := by
    rw [table]
    simpa only [BitVec.add_zero] using keys.canRead 0 2 (by decide)
  have sa : Steps (program base target) s a := dispatchIdName_steps pc live loaded readKey tableReadable
  obtain ⟨am, asp, arun, aregs⟩ := compareHalfFrame base s 14 0 0x268 0x248
  have name : s.mem.read16 (s.readReg64 .x16 + 0#64) = 0x6469#16 := by
    rw [table, BitVec.add_zero]
    exact keys.names.1
  have apc : a.pc = base + (if isId then 0x248 else 0x268) := by
    rw [compareHalfPC]
    simp only [BitVec.add_zero] at name ⊢
    have name' : s.mem.read16 (s.readReg64 .x16 + 0) = 0x6469#16 := by
      simpa using name
    rw [name']
    rfl
  have a28 : a.readReg64 .x28 = s.readReg64 .x28 := aregs 28 (by decide) (by decide)
  have a11 : a.readReg64 .x11 = s.readReg64 .x11 := aregs 11 (by decide) (by decide)
  have a10 : a.readReg64 .x10 = s.readReg64 .x10 := aregs 10 (by decide) (by decide)
  have a16 : a.readReg64 .x16 = s.readReg64 .x16 := aregs 16 (by decide) (by decide)
  by_cases id : isId
  · have id' : s.mem.read16 (s.readReg64 .x14) = 0x6469#16 := id
    let b := idWidthGate base a
    have ab : Steps (program base target) a b := idWidthGate_steps
      (by simpa [id] using apc) (arun.trans live) (am.symm ▸ loaded)
    have bmem : b.mem = s.mem := am
    have bsp : b.sp = s.sp := asp
    have brun : b.status = .Running := arun.trans live
    have bregs (r : BitVec 5) (n8 : r ≠ 8#5) (n9 : r ≠ 9#5) :
        b.readReg64 (.gpr r) = s.readReg64 (.gpr r) := aregs r n8 n9
    have bpc : b.pc = base + (if s.readReg64 .x11 = 2#64 then 0x250 else 0x494) := by
      change base + (if a.readReg64 .x11 = 2#64 then 0x250 else 0x494) = _
      rw [a11]
    by_cases exactTwo : s.readReg64 .x11 = 2#64
    · let c := compareDispatchHalf base b 10 2 0x494 0x260
      have b10 : b.readReg64 .x10 = s.readReg64 .x10 := a10
      have b16 : b.readReg64 .x16 = s.readReg64 .x16 := a16
      have wireReadable : b.mem.canRead (b.readReg64 .x10) 2 = true := by
        rw [bmem, b10]
        exact readValue id' exactTwo
      have schemeReadable : b.mem.canRead (b.readReg64 .x16 + 2#64) 2 = true := by
        rw [bmem, b16, table]
        exact keys.canRead 2 2 (by decide)
      have bc : Steps (program base target) b c := dispatchIdValue_steps
        (by simpa [exactTwo] using bpc) brun (bmem.symm ▸ loaded) wireReadable schemeReadable
      obtain ⟨cm, csp, crun, cregs⟩ := compareHalfFrame base b 10 2 0x494 0x260
      have cmem : c.mem = s.mem := cm.trans bmem
      have cr : c.status = .Running := crun.trans brun
      have ckeep (r : BitVec 5) (n8 : r ≠ 8#5) (n9 : r ≠ 9#5) :
          c.readReg64 (.gpr r) = s.readReg64 (.gpr r) := (cregs r n8 n9).trans (bregs r n8 n9)
      have cpc : c.pc = base + (if s.mem.read16 (s.readReg64 .x10) = 0x3476#16 then 0x260 else 0x494) := by
        rw [compareHalfPC]
        change base + (if b.mem.read16 (b.readReg64 .x10) = b.mem.read16 (b.readReg64 .x16 + 2#64)
          then 0x260 else 0x494) = _
        rw [bmem, b10, b16, table, keys.names.2.1]
        rfl
      have c28 : c.readReg64 .x28 = s.readReg64 .x28 := ckeep 28 (by decide) (by decide)
      have sc := appendSteps (appendSteps sa ab) bc
      by_cases scheme : s.mem.read16 (s.readReg64 .x10) = 0x3476#16
      · have valid : v4 := ⟨exactTwo, scheme⟩
        let t := (c.writeReg64 .x28 (c.readReg64 .x28 ||| 1)).setPC (base + 0x3b0)
        have ct : Steps (program base target) c t :=
          acceptId_steps (by simpa [scheme] using cpc) cr (cmem.symm ▸ loaded)
        refine ⟨t, appendSteps sc ct, cmem, csp.trans bsp, cr, ?_, ?_, ?_, ?_⟩
        · intro r n8 n9 n28
          have other : t.readReg64 (.gpr r) = c.readReg64 (.gpr r) := by
            simp [t, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, n28]
          exact other.trans (ckeep r n8 n9)
        · change base + 0x3b0 = base + (if isId then (if v4 then 0x3b0 else 0x494) else 0x268)
          rw [if_pos id, if_pos valid]
        · have value : t.readReg64 .x28 = c.readReg64 .x28 ||| 1 := by
            simp [t, Reg.x28]
          change t.readReg64 .x28 = if isId ∧ v4 then s.readReg64 .x28 ||| 1 else s.readReg64 .x28
          rw [value, c28, if_pos ⟨id, valid⟩]
        · exact fun h => False.elim (h id')
      · have invalid : ¬v4 := fun h => scheme h.2
        refine ⟨c, sc, cmem, csp.trans bsp, cr, (fun r n8 n9 _ => ckeep r n8 n9), ?_, ?_, ?_⟩
        · change c.pc = base + (if isId then (if v4 then 0x3b0 else 0x494) else 0x268)
          rw [cpc, if_pos id, if_neg invalid, if_neg scheme]
        · change c.readReg64 .x28 = if isId ∧ v4 then s.readReg64 .x28 ||| 1 else s.readReg64 .x28
          rw [c28, if_neg (fun h => invalid h.2)]
        · exact fun h => False.elim (h id')
    · have invalid : ¬v4 := fun h => exactTwo h.1
      refine ⟨b, appendSteps sa ab, bmem, bsp, brun, (fun r n8 n9 _ => bregs r n8 n9), ?_, ?_, ?_⟩
      · change b.pc = base + (if isId then (if v4 then 0x3b0 else 0x494) else 0x268)
        rw [bpc, if_pos id, if_neg invalid, if_neg exactTwo]
      · change b.readReg64 .x28 = if isId ∧ v4 then s.readReg64 .x28 ||| 1 else s.readReg64 .x28
        have same : b.readReg64 .x28 = s.readReg64 .x28 := a28
        rw [same, if_neg (fun h => invalid h.2)]
      · exact fun h => False.elim (h id')
  · refine ⟨a, sa, am, asp, arun.trans live, (fun r n8 n9 _ => aregs r n8 n9), ?_, ?_, ?_⟩
    · change a.pc = base + (if isId then (if v4 then 0x3b0 else 0x494) else 0x268)
      rw [apc, if_neg id, if_neg id]
    · change a.readReg64 .x28 = if isId ∧ v4 then s.readReg64 .x28 ||| 1 else s.readReg64 .x28
      rw [a28, if_neg (fun h => id h.1)]
    · intro _
      simp (config := {decide := true}) [a, compareDispatchHalf, Reg.x8, Reg.x9, Reg.x14]

def ipv4Gate (base : BitVec 64) (s : State) : State :=
  let key := s.readReg32 .x9
  let name := (s.mem.read16 (s.readReg64 .x16 + 4)).zeroExtend 32
  let width := s.readReg64 .x11
  let a := s.writeReg64 .x8 (name.zeroExtend 64)
  if key = name then
    (a.setPState (AddWithCarry64 width (~~~4#64) true).2).setPC
      (base + if width = 4 then 0x27c else 0x3b0)
  else (a.setPState (flags32 key name)).setPC (base + 0x3b0)

/-- The IPv4 branch reads the payload only for the `ip` name with exactly
four bytes. Non-matching keys and malformed optional values skip the store. -/
theorem ipv4Gate_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x268) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (read : s.mem.canRead (s.readReg64 .x16 + 4#64) 2 = true) :
    Steps (program base target) s (ipv4Gate base s) := by
  let key := s.readReg32 .x9
  let name := s.mem.read16 (s.readReg64 .x16 + 4#64)
  let width := s.readReg64 .x11
  let a := (s.writeReg64 .x8 (name.zeroExtend 64)).advancePC
  let b := (a.setPState (flags32 key (name.zeroExtend 32))).advancePC
  have wa : instruction base target 154 = some (.ldr .W32 .H16 false .x8 (.Offset .x16 4)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 155 = some (.addSubShift .W32 .SUBS .xzr .x9 .x8 .LSL 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wc : instruction base target 156 = some (.bCond .NE 0x140) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wd : instruction base target 157 = some (.addSubImm .W64 .SUBS .xzr .x11 4 false) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wt : instruction base target 158 = some (.bCond .NE 0x138) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0x26c := by simp [a, pc, BitVec.add_assoc]
  have bpc : b.pc = base + 0x270 := by simp [b, apc, State.setPState, BitVec.add_assoc]
  have sa : Step (program base target) s a := loadPairHalf (by decide) wa pc live loaded read
  have sb : Step (program base target) a b := by
    have a9 : a.readReg32 .x9 = key := by
      change (a.readReg64 .x9).truncate 32 = _
      simp (config := {decide := true}) [a, key, State.readReg32, Reg.x8, Reg.x9]
    have a8 : a.readReg32 .x8 = name.zeroExtend 32 := by
      change (a.readReg64 .x8).truncate 32 = _
      simp [a, Reg.x8, BitVec.truncate_eq_setWidth, BitVec.zeroExtend]
    simpa [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift32, State.readReg,
      State.writeReg, State.setPState, State.writeReg64, flags32, a9, a8, b] using
      stepLoaded (by decide) wb apc loaded live
  have zero : b.pstate.z = decide (key = name.zeroExtend 32) := flags32_zero _ _
  have branch := stepLoaded (by decide) wc bpc loaded live
  have widen : (name.zeroExtend 32).zeroExtend 64 = name.zeroExtend 64 := by
    simp [BitVec.zeroExtend]
  by_cases ip : key = name.zeroExtend 32
  · let c := b.advancePC
    let d := (c.setPState (AddWithCarry64 width (~~~4#64) true).2).advancePC
    have sc : Step (program base target) b c := by
      simpa [Program.evalInst, execInstWithSvc, ConditionHolds, zero, ip, c] using branch
    have cpc : c.pc = base + 0x274 := by simp [c, bpc, BitVec.add_assoc]
    have dpc : d.pc = base + 0x278 := by simp [d, cpc, State.setPState, BitVec.add_assoc]
    have sd : Step (program base target) c d := by
      have c11 : c.readReg64 .x11 = width := by
        change a.readReg64 .x11 = _
        simp (config := {decide := true}) [a, width, Reg.x8, Reg.x11]
      simpa [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
        State.writeReg, c11, d] using stepLoaded (by decide) wd cpc loaded live
    have z : d.pstate.z = (width == 4#64) := subZero width 4
    have eq : ipv4Gate base s = d.setPC (base + if width = 4#64 then 0x27c else 0x3b0) := by
      have match' : s.readReg32 .x9 = (s.mem.read16 (s.readReg64 .x16 + 4)).zeroExtend 32 := ip
      have extend : ((s.mem.read16 (s.readReg64 .x16 + 4)).zeroExtend 32).zeroExtend 64 =
          name.zeroExtend 64 := widen
      simp only [ipv4Gate, if_pos match', extend, d, c, b, a, State.setPState, State.advancePC, State.setPC]
      rfl
    have st : Step (program base target) d (ipv4Gate base s) := by
      rw [eq]
      have step := stepLoaded (by decide) wt dpc loaded live
      by_cases size : width = 4#64
      · have next : d.pc + 4#64 = base + 0x27c := by rw [dpc, BitVec.add_assoc]; rfl
        simpa [Program.evalInst, execInstWithSvc, ConditionHolds, z, size, next, State.advancePC] using step
      · simpa [Program.evalInst, execInstWithSvc, ConditionHolds, z, size, dpc, BitVec.add_assoc] using step
    exact .step sa (.step sb (.step sc (.step sd (.step st (.refl _)))))
  · have eq : ipv4Gate base s = b.setPC (base + 0x3b0) := by
      have miss : s.readReg32 .x9 ≠ (s.mem.read16 (s.readReg64 .x16 + 4)).zeroExtend 32 := ip
      have extend : ((s.mem.read16 (s.readReg64 .x16 + 4)).zeroExtend 32).zeroExtend 64 =
          name.zeroExtend 64 := widen
      simp only [ipv4Gate, if_neg miss, extend, b, a, State.setPState, State.advancePC, State.setPC]
      rfl
    have st : Step (program base target) b (ipv4Gate base s) := by
      rw [eq]
      simpa [Program.evalInst, execInstWithSvc, ConditionHolds, zero, ip, bpc, BitVec.add_assoc] using branch
    exact .step sa (.step sb (.step st (.refl _)))

private theorem ipv4StoreFrame (m : Memory) (out : BitVec 64) (value : BitVec 32) :
    Discv5.ENREndpoint.ARM64.Frame out m (m.write32 out value) := by
  simpa only [BitVec.add_zero] using
    Discv5.ENREndpoint.ARM64.Frame.write32 (base := out) m 0 value (by decide)

/-- The IPv4 publish path makes one four-byte field store and one eight-byte
presence-mask store. The four address bytes keep their wire order. -/
theorem publishIPv4_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x27c) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (readValue : s.mem.canRead (s.readReg64 .x10) 4 = true)
    (writeIP : s.mem.canWrite (s.readReg64 .x21 + 80#64) 4 = true)
    (readHas : s.mem.canRead (s.readReg64 .x21 + 120#64) 8 = true)
    (writeHas : s.mem.canWrite (s.readReg64 .x21 + 120#64) 8 = true)
    (apartIP : ∀ i < (program base target).code.length,
      ¬Discv5.Zero.ARM64.Within (s.readReg64 .x21 + 80#64) 32 (base + BitVec.ofNat 64 i))
    (apartHas : ∀ i < (program base target).code.length, ∀ j < 8,
      base + BitVec.ofNat 64 i ≠ s.readReg64 .x21 + 120#64 + BitVec.ofNat 64 j) :
    ∃ t, Steps (program base target) s t ∧ t.pc = base + 0x3b0 ∧ t.status = .Running ∧
      t.sp = s.sp ∧
      (∀ r : BitVec 5, r ≠ 9#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      t.mem = (s.mem.write32 (s.readReg64 .x21 + 80#64) (s.mem.read32 (s.readReg64 .x10))).write64
        (s.readReg64 .x21 + 120#64) (s.mem.read64 (s.readReg64 .x21 + 120#64) ||| 1) := by
  let value := s.mem.read32 (s.readReg64 .x10)
  let out := s.readReg64 .x21
  let ip := out + 80#64
  let has := out + 120#64
  let present := s.mem.read64 has
  let m := s.mem.write32 ip value
  let n := m.write64 has (present ||| 1#64)
  let a := (s.writeReg64 .x9 (value.zeroExtend 64)).advancePC
  let b := (a.setMem m).advancePC
  let c := (b.writeReg64 .x9 present).advancePC
  let d := (c.writeReg64 .x9 (present ||| 1#64)).advancePC
  let e := (d.setMem n).advancePC
  let t := e.setPC (base + 0x3b0)
  have wa : instruction base target 159 = some (.ldr .W32 .W32 false .x9 (.Offset .x10 0)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 160 = some (.str .W32 .x9 (.Offset .x21 80)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wc : instruction base target 161 = some (.ldr .W64 .X64 false .x9 (.Offset .x21 120)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wd : instruction base target 162 = some (.logicalImm .W64 .ORR .x9 .x9 1) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have we : instruction base target 163 = some (.str .X64 .x9 (.Offset .x21 120)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wt : instruction base target 164 = some (.b 0x120) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0x280 := by simp [a, pc, BitVec.add_assoc]
  have bpc : b.pc = base + 0x284 := by simp [b, apc, State.setMem, BitVec.add_assoc]
  have cpc : c.pc = base + 0x288 := by simp [c, bpc, BitVec.add_assoc]
  have dpc : d.pc = base + 0x28c := by simp [d, cpc, BitVec.add_assoc]
  have epc : e.pc = base + 0x290 := by simp [e, dpc, State.setMem, BitVec.add_assoc]
  have sa : Step (program base target) s a := by
    have step := stepLoaded (by decide) wa pc loaded live
    simpa [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, State.writeReg,
      Reg.x9, Reg.x10, show s.mem.canRead (s.readReg64 (.gpr 10#5)) 4 = true from readValue,
      a, value, BitVec.zeroExtend, BitVec.truncate_eq_setWidth] using step
  have a21 : a.readReg64 .x21 = out := by
    simp (config := {decide := true}) [a, out, Reg.x9, Reg.x21]
  have sb : Step (program base target) a b := by
    have step := stepLoaded (by decide) wb apc loaded live
    have grant : a.mem.canWrite ip 4 = true := writeIP
    have data : a.readReg64 .x9 = value.zeroExtend 64 := by simp [a, Reg.x9]
    have addr : a.readReg64 .x21 + 80#64 = ip := congrArg (· + 80#64) a21
    have exec : (program base target).evalInst (.str .W32 .x9 (.Offset .x21 80)) a = b := by
      simp [Program.evalInst, execInstWithSvc, execStr, evalAddrMode, checkAddrSPAligned,
        checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, addr, data,
        grant, b, m, BitVec.zeroExtend, BitVec.truncate_eq_setWidth]
      rfl
    exact exec ▸ step
  have frame : Discv5.ENREndpoint.ARM64.Frame ip s.mem m := ipv4StoreFrame s.mem ip value
  have lb : (program base target).CodeLoaded b.mem := by
    obtain ⟨align, valid, code⟩ := Crypto.ARM64.Imported.codeLoaded_iff.mp loaded
    refine Crypto.ARM64.Imported.codeLoaded_iff.mpr ⟨align, valid, ?_⟩
    intro i fits
    have same : b.mem.cells ((program base target).base + BitVec.ofNat 64 i) =
        s.mem.cells ((program base target).base + BitVec.ofNat 64 i) :=
      frame.1 _ (apartIP i fits)
    simpa only [Memory.read8, Memory.perm, Memory.isLazyFree, same] using code i fits
  have same : ∀ j < 8, b.mem.cells (has + BitVec.ofNat 64 j) = s.mem.cells (has + BitVec.ofNat 64 j) := by
    intro j small
    apply frame.1
    rintro ⟨k, within, equal⟩
    have sum : 120#64 + BitVec.ofNat 64 j = 80#64 + BitVec.ofNat 64 k := by
      change out + 120#64 + BitVec.ofNat 64 j = out + 80#64 + BitVec.ofNat 64 k at equal
      rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm out, BitVec.add_comm out] at equal
      have canceled := congrArg (fun v : BitVec 64 => v - out) equal
      simpa only [BitVec.add_sub_cancel] using canceled
    have size := congrArg BitVec.toNat sum
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at size
    rw [Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 120 + j < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 80 + k < 2 ^ 64 by omega)] at size
    omega
  have sc : Step (program base target) b c := by
    have step := stepLoaded (by decide) wc bpc lb live
    have br : b.mem.canRead has 8 = true :=
      (Discv5.ENREndpoint.ARM64.canRead_same has 8 same).trans readHas
    have bv : b.mem.read64 has = present := Discv5.ENREndpoint.ARM64.read64_same has same
    have addr : b.readReg64 .x21 + 120#64 = has := congrArg (· + 120#64) a21
    have exec : (program base target).evalInst (.ldr .W64 .X64 false .x9 (.Offset .x21 120)) b = c := by
      simp [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
        checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, State.writeReg,
        addr, br, bv, c]
    exact exec ▸ step
  have sd : Step (program base target) c d := by
    have c9 : c.readReg64 .x9 = present := by simp [c, Reg.x9]
    have step := stepLoaded (by decide) wd cpc lb live
    change Step (program base target) c ((c.writeReg64 .x9 (c.readReg64 .x9 ||| 1)).advancePC) at step
    rw [c9] at step
    exact step
  have se : Step (program base target) d e := by
    have dw : d.mem.canWrite has 8 = true :=
      (Discv5.ENREndpoint.ARM64.canWrite_frame frame 8).trans writeHas
    have d21 : d.readReg64 .x21 = out := by
      have regs : d.regs = ((a.writeReg64 .x9 present).writeReg64 .x9 (present ||| 1)).regs := rfl
      change d.regs.read 21#5 = out
      rw [regs]
      have ax : a.regs.read 21#5 = out := a21
      simpa (config := {decide := true}) [State.writeReg64, RegFile.read, RegFile.write] using ax
    have addr : d.readReg64 .x21 + 120#64 = has := congrArg (· + 120#64) d21
    have d9 : d.readReg64 .x9 = present ||| 1 := by simp [d, Reg.x9]
    have step := stepLoaded (by decide) we dpc lb live
    have exec : (program base target).evalInst (.str .X64 .x9 (.Offset .x21 120)) d = e := by
      simp [Program.evalInst, execInstWithSvc, execStr, evalAddrMode, checkAddrSPAligned,
        checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, addr, d9, e, n, dw]
      rfl
    exact exec ▸ step
  have post : (program base target).CodeLoaded e.mem := loadedAfterWordStore lb apartHas
  have st : Step (program base target) e t := by
    have step := stepLoaded (by decide) wt epc post live
    simpa [Program.evalInst, execInstWithSvc, t, epc, BitVec.add_assoc] using step
  refine ⟨t, .step sa (.step sb (.step sc (.step sd (.step se (.step st (.refl t)))))), rfl,
    live, rfl, ?_, rfl⟩
  intro r n9
  let regsState := ((s.writeReg64 .x9 (value.zeroExtend 64)).writeReg64 .x9 present).writeReg64
    .x9 (present ||| 1)
  have regs : t.regs = regsState.regs := rfl
  simp [State.readReg64, regs, regsState, State.writeReg64, RegFile.read, RegFile.write, n9]

end Discv5.ENRDecode.ARM64
