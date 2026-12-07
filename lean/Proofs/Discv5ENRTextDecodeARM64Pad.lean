import Proofs.Discv5ENRTextDecodeARM64Validate

set_option linter.unusedSimpArgs false

namespace Discv5.ENRTextDecode.ARM64

open Arm64 Discv5.Baseline

private theorem branch_bit {base : Address} {s : State} {i : Fin 104}
    (cursor : Cursor base i s) (yes no : Fin 104) (bit : Nat) (tested : Bool) (disp : Address)
    (decoded : instructions[i.val]! = .tbz .W32 tested .x3 bit disp)
    (target : BitVec.ofNat 64 (4 * i.val) + disp = BitVec.ofNat 64 (4 * yes.val))
    (next : BitVec.ofNat 64 (4 * i.val) + 4#64 = BitVec.ofNat 64 (4 * no.val))
    (take : Bool) (test : ((reg s 3).getLsbD bit == tested) = take) :
    let j := if take then yes else no
    Retires base s [plain base (4 * i.val)] (s.setPC (sitePC base j)) ∧
      Cursor base j (s.setPC (sitePC base j)) := by
  have exec : (program base).evalInst instructions[i.val]! s =
      s.setPC (sitePC base (if take then yes else no)) := by
    rw [decoded]
    change (if ((reg s 3).getLsbD bit == tested) then s.setPC (s.pc + disp)
      else s.setPC (s.pc + 4#64)) = _
    rw [test, cursor.pc, site_add base i yes disp target, site_add base i no 4#64 next]
    cases take <;> rfl
  refine ⟨jumped cursor _ ?_ exec, ⟨cursor.loaded, cursor.running, rfl⟩⟩
  rw [decoded]
  rfl

private theorem step86 {base : Address} {s : State} (start : Cursor base 86 s) :
    let t := set s 12 (reg s 3 - 1) (sitePC base 87)
    Retires base s [plain base 344] t ∧ Cursor base 87 t := by
  apply linear start _ _ (by unfold writable; decide) rfl
  change (program base).evalInst (.addSubImm .W64 .SUB (.gpr 12) .x3 1 false) s = _
  have advance : s.pc + 4#64 = sitePC base 87 := by rw [start.pc, site_add base 86 87 4#64 rfl]
  have step := Discv5.RLPHeader.ARM64.sub64 (reg s 3) (1#64)
  change (AddWithCarry64 (reg s 3) (~~~(1#64)) true).1 = _ at step
  change ((s.writeReg64 (.gpr 12) (AddWithCarry64 (reg s 3) (~~~(1#64)) true).1).advancePC) = _
  rw [step]
  change (s.writeReg64 (.gpr 12) (reg s 3 - 1)).setPC (s.pc + 4#64) = _
  rw [advance]
  rfl

private theorem load_last {base : Address} {s : State} (start : Cursor base 87 s)
    (addr : Address) (pointer : reg s 2 + reg s 12 = addr)
    (readable : s.mem.canRead addr 1 = true) :
    let t := set s 11 ((s.mem.read8 addr).zeroExtend 64) (sitePC base 88)
    Retires base s [read base 348 addr 1] t ∧ Cursor base 88 t := by
  refine ⟨retire_at start.loaded start.running 87 start.pc ?_ (set_frame _ _ _ _ (by unfold writable; decide))
    rfl ?_, ⟨start.loaded, start.running, rfl⟩⟩
  · change Access.mk s.pc (some (reg s 2 + reg s 12, 1)) none = _
    rw [pointer, start.pc]
    rfl
  · change (program base).evalInst (.ldr .W32 .B8 false (.gpr 11) (.RegOffset .x2 (.gpr 12) .UXTX 0)) s = _
    have advance : s.pc + 4#64 = sitePC base 88 := by rw [start.pc, site_add base 87 88 4#64 rfl]
    have address : s.readReg64 .x2 + s.readReg64 (.gpr 12#5) = addr := pointer
    simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, extendVal, readable, Memory.readSized, State.writeReg, State.writeReg64, State.advancePC,
      State.setPC, set, address, advance, BitVec.zeroExtend, BitVec.truncate, BitVec.setWidth_setWidth_of_le]

private abbrev low32 (s : State) (r : BitVec 5) := (reg s r).truncate 32

private theorem addOrSub32 {base : Address} {s : State} {i j : Fin 104} (start : Cursor base i s)
    (next : BitVec.ofNat 64 (4 * i.val) + 4#64 = BitVec.ofNat 64 (4 * j.val))
    (subtraction : Bool) (c : BitVec 12)
    (decoded : instructions[i.val]! =
      .addSubImm .W32 (if subtraction then .SUB else .ADD) (.gpr 12) (.gpr 11) c false) :
    let value := (if subtraction then low32 s 11 - c.zeroExtend 32 else low32 s 11 + c.zeroExtend 32)
    let t := set s 12 (value.zeroExtend 64) (sitePC base j)
    Retires base s [plain base (4 * i.val)] t ∧ Cursor base j t := by
  have advance : s.pc + 4#64 = sitePC base j := by rw [start.pc, site_add base i j 4#64 next]
  apply linear start _ _ (by unfold writable; decide)
  · rw [decoded]
    rfl
  · rw [decoded]
    cases subtraction <;>
      simp [Program.evalInst, execInstWithSvc, evalAddSub, State.readReg, State.readReg32,
        State.readReg64, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
        reg, set, sub32, add32, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le]

private theorem compare32 {base : Address} {s : State} {i j : Fin 104} (start : Cursor base i s)
    (next : BitVec.ofNat 64 (4 * i.val) + 4#64 = BitVec.ofNat 64 (4 * j.val))
    (r : BitVec 5) (c : BitVec 12)
    (decoded : instructions[i.val]! = .addSubImm .W32 .SUBS .xzr (.gpr r) c false) :
    let f := (AddWithCarry32 (low32 s r) (~~~c.zeroExtend 32) true).2
    let t := (s.setPState f).setPC (sitePC base j)
    Retires base s [plain base (4 * i.val)] t ∧ Cursor base j t := by
  have advance : s.pc + 4#64 = sitePC base j := by rw [start.pc, site_add base i j 4#64 next]
  apply flags start _
  · rw [decoded]
    rfl
  · rw [decoded]
    simp [Program.evalInst, execInstWithSvc, evalAddSub, State.readReg, State.readReg32,
      State.readReg64, State.writeReg, State.writeReg64, State.advancePC, State.setPC, State.setPState,
      reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le]

private theorem compare_cs32 (a b : BitVec 32) :
    ConditionHolds .CS (AddWithCarry32 a (~~~b) true).2 = decide (b.toNat ≤ a.toNat) := by
  have h := compare_cc32 a b
  change (!ConditionHolds .CS (AddWithCarry32 a (~~~b) true).2) = _ at h
  rw [← Bool.not_not (ConditionHolds .CS (AddWithCarry32 a (~~~b) true).2), h]
  by_cases less : a.toNat < b.toNat <;> simp [less] <;> omega

private theorem compare_hi32 (a b : BitVec 32) :
    ConditionHolds .HI (AddWithCarry32 a (~~~b) true).2 = decide (b.toNat < a.toNat) := by
  change ((ConditionHolds .CS (AddWithCarry32 a (~~~b) true).2) &&
    !(ConditionHolds .EQ (AddWithCarry32 a (~~~b) true).2)) = _
  rw [compare_cs32, compare_eq32]
  simp only [← BitVec.toNat_inj]
  by_cases same : a.toNat = b.toNat
  · simp [same]
  · by_cases less : b.toNat < a.toNat
    · simp [same, less, show b.toNat ≤ a.toNat by omega]
    · simp [same, less, show ¬b.toNat ≤ a.toNat by omega]

private theorem tst32 {base : Address} {s : State} {i j : Fin 104} (start : Cursor base i s)
    (next : BitVec.ofNat 64 (4 * i.val) + 4#64 = BitVec.ofNat 64 (4 * j.val))
    (mask : Address) (decoded : instructions[i.val]! = .logicalImm .W32 .ANDS .xzr (.gpr 12) mask) :
    let low := low32 s 12 &&& mask.truncate 32
    let f : PState := ⟨low.msb, low == 0, false, false⟩
    let t := (s.setPState f).setPC (sitePC base j)
    Retires base s [plain base (4 * i.val)] t ∧ Cursor base j t := by
  have advance : s.pc + 4#64 = sitePC base j := by rw [start.pc, site_add base i j 4#64 next]
  apply flags start _
  · rw [decoded]
    rfl
  · rw [decoded]
    simp [Program.evalInst, execInstWithSvc, evalLogical, State.readReg, State.readReg32,
      State.readReg64, State.writeReg, State.writeReg64, State.advancePC, State.setPC, State.setPState,
      reg, set, advance, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le, BitVec.setWidth_and]

private theorem pad_jump {base : Address} {s : State} {i : Fin 104} (start : Cursor base i s)
    (disp : Address) (decoded : instructions[i.val]! = .b disp)
    (dist : BitVec.ofNat 64 (4 * i.val) + disp = BitVec.ofNat 64 (4 * (37 : Fin 104).val)) :
    let t := s.setPC (sitePC base 37)
    Retires base s [plain base (4 * i.val)] t ∧ Cursor base 37 t := by
  have effect : (program base).evalInst instructions[i.val]! s = s.setPC (sitePC base 37) := by
    rw [decoded]
    change s.setPC (s.pc + disp) = _
    rw [start.pc, site_add base i 37 disp dist]
  refine ⟨jumped start _ ?_ effect, ⟨start.loaded, start.running, rfl⟩⟩
  rw [decoded]
  rfl


def padClassificationTrace (base : Address) (byte : BitVec 8) : List Access :=
  plainTrace base [352, 356, 360] ++
  (if upper byte then [] else
    plainTrace base [364, 368, 372] ++
      if 97 ≤ byte.toNat then [] else plainTrace base [376, 380, 384])

def padRank (byte : BitVec 8) : BitVec 32 :=
  if upper byte then byte.zeroExtend 32 - 65
  else if 97 ≤ byte.toNat then byte.zeroExtend 32 - 71
  else byte.zeroExtend 32 + 4

def padClassReject (byte : BitVec 8) : Prop :=
  ¬upper byte ∧ byte.toNat < 97 ∧ 57 < byte.toNat

instance (byte : BitVec 8) : Decidable (padClassReject byte) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The cold block changes only temporary registers 11 and 12 and condition flags. -/
structure PadFrame (s t : State) : Prop where
  memory : t.mem = s.mem
  args : ∀ r : Fin 4, reg t (BitVec.ofNat 5 r.val) = reg s (BitVec.ofNat 5 r.val)

theorem PadFrame.trans {a b c : State} (ab : PadFrame a b) (bc : PadFrame b c) : PadFrame a c :=
  ⟨bc.memory.trans ab.memory, fun r => (bc.args r).trans (ab.args r)⟩

private theorem PadFrame.write {s : State} {r : BitVec 5} (hi : 4 ≤ r.toNat)
    (general : r ≠ 31) (v pc : Address) : PadFrame s (set s r v pc) := by
  refine ⟨rfl, fun q => reg_set_other _ _ _ _ _ general ?_ ?_⟩
  · have h := q.isLt
    intro eq
    have := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat] at this
    omega
  · have h := q.isLt
    intro eq
    have := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat] at this
    omega

private theorem PadFrame.pc (s : State) (pc : Address) : PadFrame s (s.setPC pc) :=
  ⟨rfl, fun _ => rfl⟩

private theorem PadFrame.flags (s : State) (f : PState) (pc : Address) :
    PadFrame s ((s.setPState f).setPC pc) := ⟨rfl, fun _ => rfl⟩

theorem subtype_rank (byte : BitVec 8) (v : BitVec 6)
    (parsed : alphabet byte = some v) (short : Bool) :
    (¬padClassReject byte ∧ (padRank byte &&& (if short then 15#32 else 3#32)) = 0#32) ↔
      v.toNat % (if short then 16 else 4) = 0 := by
  revert short parsed v byte
  decide +kernel

private theorem low_after {s : State} {r q : BitVec 5} (v : BitVec 32) (pc : Address)
    (general : r ≠ 31) (known : r = q) :
    low32 (set s r (v.zeroExtend 64) pc) q = v := by
  subst q
  change (reg (set s r (v.zeroExtend 64) pc) r).truncate 32 = v
  rw [reg_set_same _ _ _ _ general]
  simp [BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le]

private theorem class_replay {base : Address} {s : State} (start : Cursor base 88 s)
    (byte : BitVec 8) (inReg : low32 s 11 = byte.zeroExtend 32) :
    ∃ t, Retires base s (padClassificationTrace base byte) t ∧
      Cursor base (if padClassReject byte then 84 else 97) t ∧ PadFrame s t ∧
      (¬padClassReject byte → low32 t 12 = padRank byte) := by
  let a := set s 12 ((low32 s 11 - 65).zeroExtend 64) (sitePC base 89)
  obtain ⟨ra, ca⟩ := addOrSub32 start (j := 89) rfl true 65 rfl
  let b := (a.setPState (AddWithCarry32 (low32 a 12) (~~~26#32) true).2).setPC (sitePC base 90)
  obtain ⟨rb, cb⟩ := compare32 ca (j := 90) rfl 12 26 rfl
  have lowA : low32 a 12 = byte.zeroExtend 32 - 65 := by
    change low32 (set s 12 ((low32 s 11 - 65).zeroExtend 64) _) 12 = _
    rw [low_after _ _ (by decide) rfl, inReg]
  have findUpper : ConditionHolds .CC b.pstate = decide (upper byte) := by
    change ConditionHolds .CC (AddWithCarry32 (low32 a 12) (~~~26#32) true).2 = _
    rw [compare_cc32, lowA]
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using (upper_check byte))
  have fAB : PadFrame s b :=
    (PadFrame.write (r := 12#5) (by decide) (by decide) _ _).trans (PadFrame.flags a _ _)
  by_cases up : upper byte
  · obtain ⟨rc, cc⟩ := branch cb 97 91 .CC 28 rfl rfl rfl true (by change ConditionHolds _ b.pstate = _; rw [findUpper]; simp [up])
    let c := b.setPC (sitePC base 97)
    have accepted : ¬padClassReject byte := fun h => h.1 up
    refine ⟨c, ?_, ?_, fAB.trans (PadFrame.pc b _), ?_⟩
    · simpa [padClassificationTrace, plainTrace, up] using ra.trans (rb.trans rc)
    · rw [if_neg accepted]
      exact cc
    · intro _
      simpa [c, b, padRank, up, reg_pc, reg_flags] using lowA
  obtain ⟨rc, cc⟩ := branch cb 97 91 .CC 28 rfl rfl rfl false (by change ConditionHolds _ b.pstate = _; rw [findUpper]; simp [up])
  let c := b.setPC (sitePC base 91)
  let d := set c 12 ((low32 c 11 - 71).zeroExtend 64) (sitePC base 92)
  obtain ⟨rd, cd⟩ := addOrSub32 cc (j := 92) rfl true 71 rfl
  let e := (d.setPState (AddWithCarry32 (low32 d 11) (~~~97#32) true).2).setPC (sitePC base 93)
  obtain ⟨re, ce⟩ := compare32 cd (j := 93) rfl 11 97 rfl
  have lowC : low32 c 11 = byte.zeroExtend 32 := by
    simpa (discharger := decide) only [c, b, a, reg_pc, reg_flags, reg_set_other] using inReg
  have lowD11 : low32 d 11 = byte.zeroExtend 32 := by
    simpa (discharger := decide) only [d, reg_set_other] using lowC
  have lowD12 : low32 d 12 = byte.zeroExtend 32 - 71 := by
    change low32 (set c 12 ((low32 c 11 - 71).zeroExtend 64) _) 12 = _
    rw [low_after _ _ (by decide) rfl, lowC]
  have findLower : ConditionHolds .CS e.pstate = decide (97 ≤ byte.toNat) := by
    change ConditionHolds .CS (AddWithCarry32 (low32 d 11) (~~~97#32) true).2 = _
    rw [compare_cs32, lowD11]
    have byteBound := byte.isLt
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show byte.toNat < 2^32 by omega)]
  have fAE : PadFrame s e :=
    ((fAB.trans (PadFrame.pc b _)).trans (PadFrame.write (r := 12#5) (by decide) (by decide) _ _)).trans
      (PadFrame.flags d _ _)
  have pre := ra.trans (rb.trans (rc.trans (rd.trans re)))
  by_cases lo : 97 ≤ byte.toNat
  · obtain ⟨rf, cf⟩ := branch ce 97 94 .CS 16 rfl rfl rfl true (by change ConditionHolds _ e.pstate = _; rw [findLower]; simp [lo])
    let f := e.setPC (sitePC base 97)
    have accepted : ¬padClassReject byte := fun h => (Nat.not_lt_of_ge lo) h.2.1
    refine ⟨f, ?_, ?_, fAE.trans (PadFrame.pc e _), ?_⟩
    · simpa [padClassificationTrace, plainTrace, up, lo] using pre.trans rf
    · rw [if_neg accepted]
      exact cf
    · intro _
      simpa [f, e, padRank, up, lo, reg_pc, reg_flags] using lowD12
  obtain ⟨rf, cf⟩ := branch ce 97 94 .CS 16 rfl rfl rfl false (by change ConditionHolds _ e.pstate = _; rw [findLower]; simp [lo])
  let f := e.setPC (sitePC base 94)
  let g := set f 12 ((low32 f 11 + 4).zeroExtend 64) (sitePC base 95)
  obtain ⟨rg, cg⟩ := addOrSub32 cf (j := 95) rfl false 4 rfl
  let h := (g.setPState (AddWithCarry32 (low32 g 11) (~~~57#32) true).2).setPC (sitePC base 96)
  obtain ⟨rh, ch⟩ := compare32 cg (j := 96) rfl 11 57 rfl
  have lowF : low32 f 11 = byte.zeroExtend 32 := by
    simpa only [f, e, reg_pc, reg_flags] using lowD11
  have lowG11 : low32 g 11 = byte.zeroExtend 32 := by
    simpa (discharger := decide) only [g, reg_set_other] using lowF
  have lowG12 : low32 g 12 = byte.zeroExtend 32 + 4 := by
    change low32 (set f 12 ((low32 f 11 + 4).zeroExtend 64) _) 12 = _
    rw [low_after _ _ (by decide) rfl, lowF]
  have findBad : ConditionHolds .HI h.pstate = decide (padClassReject byte) := by
    change ConditionHolds .HI (AddWithCarry32 (low32 g 11) (~~~57#32) true).2 = _
    rw [compare_hi32, lowG11]
    have byteBound := byte.isLt
    simp [padClassReject, up, Nat.lt_of_not_ge lo, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (show byte.toNat < 2^32 by omega)]
  let fin := h.setPC (sitePC base (if padClassReject byte then 84 else 97))
  obtain ⟨ri, ci⟩ := branch ch 84 97 .HI (-48) rfl rfl rfl (decide (padClassReject byte)) findBad
  have framed : PadFrame s fin :=
    (((fAE.trans (PadFrame.pc e _)).trans (PadFrame.write (r := 12#5) (by decide) (by decide) _ _)).trans
       (PadFrame.flags g _ _)).trans (PadFrame.pc h _)
  refine ⟨fin, ?_, ?_, framed, ?_⟩
  · have full := pre.trans (rf.trans (rg.trans (rh.trans ri)))
    simpa [fin, padClassificationTrace, plainTrace, up, lo] using full
  · simpa [fin] using ci
  · intro _
    simpa [fin, h, padRank, up, lo, reg_pc, reg_flags] using lowG12


def padMaskTrace (base : Address) (byte : BitVec 8) (short : Bool) : List Access :=
  if padClassReject byte then [] else
    [plain base 388] ++
      (if short then plainTrace base [392, 396] else plainTrace base [404, 408]) ++
      if (padRank byte &&& (if short then 15#32 else 3#32)) = 0#32 then
        [plain base (if short then 400 else 412)]
      else []

private theorem pad_mask {base : Address} {s : State} (start : Cursor base 97 s)
    (byte : BitVec 8) (legal : ¬padClassReject byte) (rank : low32 s 12 = padRank byte) :
    let short := !(reg s 3).getLsbD 0
    let accepted := (padRank byte &&& (if short then 15#32 else 3#32)) = 0#32
    ∃ t, Retires base s (padMaskTrace base byte short) t ∧
      Cursor base (if accepted then 37 else 84) t ∧ PadFrame s t := by
  have bit : ((reg s 3).getLsbD 0 == true) = (reg s 3).getLsbD 0 := by simp
  by_cases short : (reg s 3).getLsbD 0 = false
  · have shortBit : (!(reg s 3).getLsbD 0) = true := by rw [short]; rfl
    obtain ⟨ra, ca⟩ := branch_bit start 101 98 0 true 16 rfl rfl rfl false (bit.trans short)
    let a := s.setPC (sitePC base 98)
    let low := low32 a 12 &&& 15#32
    let b := (a.setPState ⟨low.msb, low == 0, false, false⟩).setPC (sitePC base 99)
    obtain ⟨rb, cb⟩ := tst32 ca (j := 99) rfl 0x0000000f0000000f rfl
    have zeroTest : ConditionHolds .NE b.pstate = decide (¬ (padRank byte &&& 15#32) = 0#32) := by
      change (!(low == 0)) = _
      change (!((low32 s 12 &&& 15#32) == 0)) = _
      rw [rank]
      exact Bool.eq_iff_iff.mpr (by simp only [Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq]; exact Iff.rfl)
    have pre := ra.trans rb
    have framed : PadFrame s b :=
      (PadFrame.pc s (sitePC base 98)).trans (PadFrame.flags a _ (sitePC base 99))
    by_cases accepted : (padRank byte &&& 15#32) = 0#32
    · obtain ⟨rc, cc⟩ := branch cb 84 100 .NE (-60) rfl rfl rfl false (by change ConditionHolds .NE b.pstate = _; rw [zeroTest]; simp [accepted])
      obtain ⟨rd, cd⟩ := pad_jump cc (-252) rfl rfl
      refine ⟨(b.setPC (sitePC base 100)).setPC (sitePC base 37), ?_, ?_,
        (framed.trans (PadFrame.pc b (sitePC base 100))).trans (PadFrame.pc _ _)⟩
      · simpa only [padMaskTrace, if_neg legal, shortBit, Bool.false_eq_true, if_true, if_false,
          if_pos accepted, plainTrace, List.map_cons, List.map_nil, List.append_nil, List.cons_append] using pre.trans (rc.trans rd)
      · simpa only [shortBit, Bool.false_eq_true, if_true, if_false, accepted] using cd
    · obtain ⟨rc, cc⟩ := branch cb 84 100 .NE (-60) rfl rfl rfl true (by change ConditionHolds .NE b.pstate = _; rw [zeroTest]; simp [accepted])
      refine ⟨b.setPC (sitePC base 84), ?_, ?_, framed.trans (PadFrame.pc b _)⟩
      · simpa only [padMaskTrace, if_neg legal, shortBit, Bool.false_eq_true, if_true, if_false,
          if_neg accepted, plainTrace, List.map_cons, List.map_nil, List.append_nil, List.cons_append] using pre.trans rc
      · simpa only [shortBit, Bool.false_eq_true, if_true, if_false, accepted] using cc
  · have odd : (reg s 3).getLsbD 0 = true := by cases bitValue : (reg s 3).getLsbD 0 <;> simp_all
    have shortBit : (!(reg s 3).getLsbD 0) = false := by rw [odd]; rfl
    obtain ⟨ra, ca⟩ := branch_bit start 101 98 0 true 16 rfl rfl rfl true (bit.trans odd)
    let a := s.setPC (sitePC base 101)
    let low := low32 a 12 &&& 3#32
    let b := (a.setPState ⟨low.msb, low == 0, false, false⟩).setPC (sitePC base 102)
    obtain ⟨rb, cb⟩ := tst32 ca (j := 102) rfl 0x0000000300000003 rfl
    have zeroTest : ConditionHolds .NE b.pstate = decide (¬ (padRank byte &&& 3#32) = 0#32) := by
      change (!(low == 0)) = _
      change (!((low32 s 12 &&& 3#32) == 0)) = _
      rw [rank]
      exact Bool.eq_iff_iff.mpr (by simp only [Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq]; exact Iff.rfl)
    have pre := ra.trans rb
    have framed : PadFrame s b :=
      (PadFrame.pc s (sitePC base 101)).trans (PadFrame.flags a _ (sitePC base 102))
    by_cases accepted : (padRank byte &&& 3#32) = 0#32
    · obtain ⟨rc, cc⟩ := branch cb 84 103 .NE (-72) rfl rfl rfl false (by change ConditionHolds .NE b.pstate = _; rw [zeroTest]; simp [accepted])
      obtain ⟨rd, cd⟩ := pad_jump cc (-264) rfl rfl
      refine ⟨(b.setPC (sitePC base 103)).setPC (sitePC base 37), ?_, ?_,
        (framed.trans (PadFrame.pc b (sitePC base 103))).trans (PadFrame.pc _ _)⟩
      · simpa only [padMaskTrace, if_neg legal, shortBit, Bool.false_eq_true, if_true, if_false,
          if_pos accepted, plainTrace, List.map_cons, List.map_nil, List.append_nil, List.cons_append] using pre.trans (rc.trans rd)
      · simpa only [shortBit, Bool.false_eq_true, if_true, if_false, accepted] using cd
    · obtain ⟨rc, cc⟩ := branch cb 84 103 .NE (-72) rfl rfl rfl true (by change ConditionHolds .NE b.pstate = _; rw [zeroTest]; simp [accepted])
      refine ⟨b.setPC (sitePC base 84), ?_, ?_, framed.trans (PadFrame.pc b _)⟩
      · simpa only [padMaskTrace, if_neg legal, shortBit, Bool.false_eq_true, if_true, if_false,
          if_neg accepted, plainTrace, List.map_cons, List.map_nil, List.append_nil, List.cons_append] using pre.trans rc
      · simpa only [shortBit, Bool.false_eq_true, if_true, if_false, accepted] using cc

def tailAddress (src : Address) (len : Nat) : Address := src + BitVec.ofNat 64 (len - 1)

def padAllows (m : Memory) (src : Address) (len : Nat) : Prop :=
  if len % 4 < 2 then True else
    let byte := m.read8 (tailAddress src len)
    ¬padClassReject byte ∧ (padRank byte &&& (if len % 2 = 0 then 15#32 else 3#32)) = 0#32

instance (m : Memory) (src : Address) (len : Nat) : Decidable (padAllows m src len) := by
  unfold padAllows
  split <;> infer_instance

def padTrace (base : Address) (m : Memory) (src : Address) (len : Nat) : List Access :=
  [plain base 340] ++
  if len % 4 < 2 then [] else
    let a := tailAddress src len
    [plain base 344, read base 348 a 1] ++
      padClassificationTrace base (m.read8 a) ++ padMaskTrace base (m.read8 a) (len % 2 = 0)

private theorem len_bit (len : Nat) (_bound : len < 2^64) :
    (BitVec.ofNat 64 len).getLsbD 1 = decide (2 ≤ len % 4) := by
  rw [BitVec.getLsbD_ofNat]
  have : len.testBit 1 = decide (2 ≤ len % 4) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    simp only [show 2^1 = 2 by decide]
    have test : len / 2 % 2 = 1 ↔ 2 ≤ len % 4 := by omega
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using test
  simpa using this

private theorem len_odd (len : Nat) :
    (!(BitVec.ofNat 64 len).getLsbD 0) = decide (len % 2 = 0) := by
  rw [BitVec.getLsbD_ofNat]
  simp only [Nat.testBit_zero]
  have range : len % 2 = 0 ∨ len % 2 = 1 := by omega
  cases range with
  | inl zero => simp [zero]
  | inr one => simp [one]

theorem pad_replay {base src : Address} {s : State} (start : Cursor base 85 s)
    (len : Nat) (bound : len < 2^64) (atBody : reg s 2 = src) (count : reg s 3 = BitVec.ofNat 64 len)
    (readable : ∀ j < len, s.mem.canRead (src + BitVec.ofNat 64 j) 1 = true) :
    ∃ t, Retires base s (padTrace base s.mem src len) t ∧
      Cursor base (if padAllows s.mem src len then 37 else 84) t ∧ PadFrame s t := by
  have bit : ((reg s 3).getLsbD 1 == false) = decide (len % 4 < 2) := by
    rw [count, len_bit len bound]
    by_cases h : len % 4 < 2
    · simp [h, show ¬2 ≤ len % 4 by omega]
    · simp [h, show 2 ≤ len % 4 by omega]
  by_cases full : len % 4 < 2
  · obtain ⟨ra, ca⟩ := branch_bit start 37 86 1 false (-192) rfl rfl rfl true (by rw [bit]; simp [full])
    refine ⟨s.setPC (sitePC base 37), ?_, ?_, PadFrame.pc s _⟩
    · simpa [padTrace, full] using ra
    · simpa [padAllows, full] using ca
  obtain ⟨ra, ca⟩ := branch_bit start 37 86 1 false (-192) rfl rfl rfl false (by rw [bit]; simp [full])
  let a := s.setPC (sitePC base 86)
  let b := set a 12 (reg a 3 - 1) (sitePC base 87)
  obtain ⟨rb, cb⟩ := step86 ca
  have positive : 0 < len := by omega
  have addr : reg b 2 + reg b 12 = tailAddress src len := by
    dsimp only [b, a, tailAddress]
    simp (discharger := decide) only [reg_set_other, reg_set_same, reg_pc, atBody, count]
    have repr : BitVec.ofNat 64 len = BitVec.ofNat 64 (len - 1) + 1#64 := by
      rw [← BitVec.ofNat_add]
      congr 1
      omega
    change src + (BitVec.ofNat 64 len - 1#64) = _
    rw [repr, BitVec.add_sub_cancel]
  let loc := tailAddress src len
  have grant : b.mem.canRead loc 1 = true := readable _ (by omega)
  obtain ⟨rc, cc⟩ := load_last cb loc addr grant
  let c := set b 11 ((b.mem.read8 loc).zeroExtend 64) (sitePC base 88)
  let byte := s.mem.read8 loc
  have inReg : low32 c 11 = byte.zeroExtend 32 := by
    change (reg (set b 11 _ _) 11).truncate 32 = _
    rw [reg_set_same _ _ _ _ (by decide), widen_twice]
    rfl
  obtain ⟨d, rd, cd, fd, rank⟩ := class_replay cc byte inReg
  have f0 : PadFrame s c :=
    ((PadFrame.pc s (sitePC base 86)).trans (PadFrame.write (r := 12#5) (by decide) (by decide) _ _)).trans
      (PadFrame.write (r := 11#5) (by decide) (by decide) _ _)
  have frame := f0.trans fd
  have pre := ra.trans (rb.trans (rc.trans rd))
  by_cases invalid : padClassReject byte
  · rw [if_pos invalid] at cd
    refine ⟨d, ?_, ?_, frame⟩
    · simpa [padTrace, full, padMaskTrace, invalid, byte, loc, List.append_assoc] using pre
    · simpa [padAllows, full, invalid, byte, loc] using cd
  rw [if_neg invalid] at cd
  obtain ⟨t, rt, ct, finalFrame⟩ := pad_mask cd byte invalid (rank invalid)
  have atLen : reg d 3 = BitVec.ofNat 64 len := (frame.args (3 : Fin 4)).trans count
  have short : (!(reg d 3).getLsbD 0) = decide (len % 2 = 0) := by rw [atLen, len_odd]
  change Retires base d (padMaskTrace base byte (!(reg d 3).getLsbD 0)) t at rt
  change Cursor base (if (padRank byte &&& (if (!(reg d 3).getLsbD 0) then 15#32 else 3#32)) = 0#32
    then 37 else 84) t at ct
  rw [short] at rt ct
  refine ⟨t, ?_, ?_, frame.trans finalFrame⟩
  · by_cases even : len % 2 = 0 <;>
      simpa [padTrace, full, short, even, byte, loc, List.append_assoc] using pre.trans rt
  · by_cases even : len % 2 = 0 <;>
      simpa [padAllows, full, short, even, invalid, byte, loc] using ct

end Discv5.ENRTextDecode.ARM64
