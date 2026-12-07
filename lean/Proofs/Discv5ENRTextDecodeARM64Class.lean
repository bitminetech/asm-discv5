import Proofs.Discv5ENRTextDecodeARM64Scalar

set_option linter.unusedSimpArgs false

namespace Discv5.ENRTextDecode.ARM64

open Arm64 Discv5.Baseline

theorem upper_check (byte : BitVec 8) :
    ((byte.zeroExtend 32) - 65#32).toNat < 26 ↔ upper byte := by
  have size := byte.isLt
  simp only [BitVec.toNat_sub, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, upper]
  omega

theorem lower_check (byte : BitVec 8) :
    ((byte.zeroExtend 32) - 97#32).toNat < 26 ↔ lower byte := by
  have size := byte.isLt
  simp only [BitVec.toNat_sub, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, lower]
  omega

theorem digit_check (byte : BitVec 8) :
    ((byte.zeroExtend 32) - 48#32).toNat < 10 ↔ digit byte := by
  have size := byte.isLt
  simp only [BitVec.toNat_sub, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, digit]
  omega

def validationClassTrace (base : Address) (byte : BitVec 8) : List Access :=
  plainTrace base [92, 96, 100] ++ if upper byte then [] else
    plainTrace base [104, 108, 112] ++ if lower byte then [] else
    plainTrace base [116, 120, 124] ++ if digit byte then [] else
    plainTrace base [128, 132] ++ if byte = 45#8 then [] else
    plainTrace base [136, 140] ++ if byte = 95#8 then [] else [plain base 144]

def decodingClassTrace (base : Address) (byte : BitVec 8) : List Access :=
  plainTrace base [212, 216, 220] ++ if upper byte then [] else
    plainTrace base [224, 228, 232, 236] ++ if lower byte then [] else
    plainTrace base [240, 244, 248, 252] ++ if digit byte then [] else
    plainTrace base [256, 260, 264] ++ if byte = 45#8 then [] else
    plainTrace base [268, 272, 276]

theorem reg_written (s : State) (r q : BitVec 5) (v : Address) (rr : r ≠ 31#5) (qq : q ≠ 31#5) :
    reg (s.writeReg64 (.gpr r) v) q = if q = r then v else reg s q :=
  reg_set s r q v s.pc rr qq

theorem widen_twice (b : BitVec 8) : (b.zeroExtend 64).truncate 32 = b.zeroExtend 32 := by
  simp [BitVec.zeroExtend, BitVec.truncate, BitVec.setWidth_setWidth_of_le]

theorem widen_recover (b c : BitVec 8) : b.zeroExtend 32 = c.zeroExtend 32 ↔ b = c := by
  constructor
  · intro same
    have bytes := congrArg (BitVec.truncate 8) same
    simpa [BitVec.zeroExtend, BitVec.truncate, BitVec.setWidth_setWidth_of_le] using bytes
  · intro h
    rw [h]

private theorem taken_upper {byte : BitVec 8} :
    ConditionHolds .CC (AddWithCarry32 (byte.zeroExtend 32 - 65#32) (~~~(26#32)) true).2 =
      decide (upper byte) := by rw [compare_cc32]; exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using upper_check byte)

private theorem taken_lower {byte : BitVec 8} :
    ConditionHolds .CC (AddWithCarry32 (byte.zeroExtend 32 - 97#32) (~~~(26#32)) true).2 =
      decide (lower byte) := by rw [compare_cc32]; exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using lower_check byte)

private theorem taken_digit {byte : BitVec 8} :
    ConditionHolds .CC (AddWithCarry32 (byte.zeroExtend 32 - 48#32) (~~~(10#32)) true).2 =
      decide (digit byte) := by rw [compare_cc32]; exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using digit_check byte)

private theorem taken_equal {byte target : BitVec 8} :
    ConditionHolds .EQ (AddWithCarry32 (byte.zeroExtend 32) (~~~(target.zeroExtend 32)) true).2 =
      decide (byte = target) := by rw [compare_eq32]; exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using widen_recover byte target)

private theorem taken_ne {byte target : BitVec 8} :
    ConditionHolds .NE (AddWithCarry32 (byte.zeroExtend 32) (~~~(target.zeroExtend 32)) true).2 =
      decide (byte ≠ target) := by
  change (!ConditionHolds .EQ _) = _
  rw [taken_equal]
  by_cases h : byte = target <;> simp [h]


structure Frame (r : BitVec 5) (s t : State) : Prop where
  mem : t.mem = s.mem
  regs : ∀ q : BitVec 5, q ≠ r → q ≠ 31#5 → reg t q = reg s q

theorem Frame.trans {r : BitVec 5} {s t u : State} (st : Frame r s t) (tu : Frame r t u) : Frame r s u :=
  ⟨tu.mem.trans st.mem, fun q neq sp => (tu.regs q neq sp).trans (st.regs q neq sp)⟩

private theorem Frame.set (s : State) (r : BitVec 5) (v pc : Address) (ok : r ≠ 31#5) :
    Frame r s (set s r v pc) := ⟨rfl, fun q neq sp => reg_set_other s r q v pc ok sp neq⟩

private theorem Frame.pc (r : BitVec 5) (s : State) (pc : Address) : Frame r s (s.setPC pc) :=
  ⟨rfl, fun _ _ _ => rfl⟩

private theorem Frame.flag (r : BitVec 5) (s : State) (flags : PState) (pc : Address) :
    Frame r s ((s.setPState flags).setPC pc) := ⟨rfl, fun _ _ _ => rfl⟩

private theorem check_upper {base : Address} {s : State}
    (start : Cursor base 23 s) (byte : BitVec 8) (known : reg s 11 = byte.zeroExtend 64) :
    ∃ t, Retires base s (plainTrace base [92, 96, 100]) t ∧
      Cursor base (if upper byte then 19 else 26) t ∧ Frame 12 s t := by
  let a := set s 12 (((reg s 11).truncate 32 - 65#32).zeroExtend 64) (sitePC base 24)
  obtain ⟨ra, ca⟩ := step_23 start
  have frameA : Frame 12 s a := Frame.set _ _ _ _ (by decide)
  let pstate := (AddWithCarry32 ((reg a 12).truncate 32) (~~~(26#32)) true).2
  let b := (a.setPState pstate).setPC (sitePC base 25)
  obtain ⟨rb, cb⟩ := step_24 ca
  have frameB : Frame 12 a b := Frame.flag _ _ _ _
  have compare : (reg a 12).truncate 32 = byte.zeroExtend 32 - 65#32 := by
    dsimp only [a]
    rw [reg_set_same _ _ _ _ (by decide), known, widen_twice]
    simp [BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le]
  have condition : ConditionHolds .CC b.pstate = decide (upper byte) := by
    change ConditionHolds .CC pstate = _
    unfold pstate
    rw [compare]
    exact taken_upper
  by_cases good : upper byte
  · have flag : ConditionHolds .CC b.pstate = true := by
      change ConditionHolds .CC b.pstate = _
      rw [condition]
      simp [good]
    obtain ⟨rt, ct⟩ := branch cb 19 26
      .CC (-24) rfl rfl rfl true flag
    refine ⟨b.setPC (sitePC base 19), ?_, ?_, frameA.trans (frameB.trans (Frame.pc _ _ _))⟩
    · simpa only [plainTrace,List.map_cons,List.map_nil] using ra.trans (rb.trans (rt))
    · rw [if_pos good]
      exact ct
  · have flag : ConditionHolds .CC b.pstate = false := by
      change ConditionHolds .CC b.pstate = _
      rw [condition]
      simp [good]
    obtain ⟨rt, ct⟩ := branch cb 19 26
      .CC (-24) rfl rfl rfl false flag
    refine ⟨b.setPC (sitePC base 26), ?_, ?_, frameA.trans (frameB.trans (Frame.pc _ _ _))⟩
    · simpa only [plainTrace,List.map_cons,List.map_nil] using ra.trans (rb.trans (rt))
    · rw [if_neg good]
      exact ct

private theorem check_lower {base : Address} {s : State}
    (start : Cursor base 26 s) (byte : BitVec 8) (known : reg s 11 = byte.zeroExtend 64) :
    ∃ t, Retires base s (plainTrace base [104, 108, 112]) t ∧
      Cursor base (if lower byte then 19 else 29) t ∧ Frame 12 s t := by
  let a := set s 12 (((reg s 11).truncate 32 - 97#32).zeroExtend 64) (sitePC base 27)
  obtain ⟨ra, ca⟩ := step_26 start
  have frameA : Frame 12 s a := Frame.set _ _ _ _ (by decide)
  let pstate := (AddWithCarry32 ((reg a 12).truncate 32) (~~~(26#32)) true).2
  let b := (a.setPState pstate).setPC (sitePC base 28)
  obtain ⟨rb, cb⟩ := step_27 ca
  have frameB : Frame 12 a b := Frame.flag _ _ _ _
  have compare : (reg a 12).truncate 32 = byte.zeroExtend 32 - 97#32 := by
    dsimp only [a]
    rw [reg_set_same _ _ _ _ (by decide), known, widen_twice]
    simp [BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le]
  have condition : ConditionHolds .CC b.pstate = decide (lower byte) := by
    change ConditionHolds .CC pstate = _
    unfold pstate
    rw [compare]
    exact taken_lower
  by_cases good : lower byte
  · have flag : ConditionHolds .CC b.pstate = true := by
      change ConditionHolds .CC b.pstate = _
      rw [condition]
      simp [good]
    obtain ⟨rt, ct⟩ := branch cb 19 29
      .CC (-36) rfl rfl rfl true flag
    refine ⟨b.setPC (sitePC base 19), ?_, ?_, frameA.trans (frameB.trans (Frame.pc _ _ _))⟩
    · simpa only [plainTrace,List.map_cons,List.map_nil] using ra.trans (rb.trans (rt))
    · rw [if_pos good]
      exact ct
  · have flag : ConditionHolds .CC b.pstate = false := by
      change ConditionHolds .CC b.pstate = _
      rw [condition]
      simp [good]
    obtain ⟨rt, ct⟩ := branch cb 19 29
      .CC (-36) rfl rfl rfl false flag
    refine ⟨b.setPC (sitePC base 29), ?_, ?_, frameA.trans (frameB.trans (Frame.pc _ _ _))⟩
    · simpa only [plainTrace,List.map_cons,List.map_nil] using ra.trans (rb.trans (rt))
    · rw [if_neg good]
      exact ct

private theorem check_digit {base : Address} {s : State}
    (start : Cursor base 29 s) (byte : BitVec 8) (known : reg s 11 = byte.zeroExtend 64) :
    ∃ t, Retires base s (plainTrace base [116, 120, 124]) t ∧
      Cursor base (if digit byte then 19 else 32) t ∧ Frame 12 s t := by
  let a := set s 12 (((reg s 11).truncate 32 - 48#32).zeroExtend 64) (sitePC base 30)
  obtain ⟨ra, ca⟩ := step_29 start
  have frameA : Frame 12 s a := Frame.set _ _ _ _ (by decide)
  let pstate := (AddWithCarry32 ((reg a 12).truncate 32) (~~~(10#32)) true).2
  let b := (a.setPState pstate).setPC (sitePC base 31)
  obtain ⟨rb, cb⟩ := step_30 ca
  have frameB : Frame 12 a b := Frame.flag _ _ _ _
  have compare : (reg a 12).truncate 32 = byte.zeroExtend 32 - 48#32 := by
    dsimp only [a]
    rw [reg_set_same _ _ _ _ (by decide), known, widen_twice]
    simp [BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le]
  have condition : ConditionHolds .CC b.pstate = decide (digit byte) := by
    change ConditionHolds .CC pstate = _
    unfold pstate
    rw [compare]
    exact taken_digit
  by_cases good : digit byte
  · have flag : ConditionHolds .CC b.pstate = true := by
      change ConditionHolds .CC b.pstate = _
      rw [condition]
      simp [good]
    obtain ⟨rt, ct⟩ := branch cb 19 32
      .CC (-48) rfl rfl rfl true flag
    refine ⟨b.setPC (sitePC base 19), ?_, ?_, frameA.trans (frameB.trans (Frame.pc _ _ _))⟩
    · simpa only [plainTrace,List.map_cons,List.map_nil] using ra.trans (rb.trans (rt))
    · rw [if_pos good]
      exact ct
  · have flag : ConditionHolds .CC b.pstate = false := by
      change ConditionHolds .CC b.pstate = _
      rw [condition]
      simp [good]
    obtain ⟨rt, ct⟩ := branch cb 19 32
      .CC (-48) rfl rfl rfl false flag
    refine ⟨b.setPC (sitePC base 32), ?_, ?_, frameA.trans (frameB.trans (Frame.pc _ _ _))⟩
    · simpa only [plainTrace,List.map_cons,List.map_nil] using ra.trans (rb.trans (rt))
    · rw [if_neg good]
      exact ct

private theorem check_dash {base : Address} {s : State}
    (start : Cursor base 32 s) (byte : BitVec 8) (known : reg s 11 = byte.zeroExtend 64) :
    ∃ t, Retires base s (plainTrace base [128, 132]) t ∧
      Cursor base (if byte = 45#8 then 19 else 34) t ∧ Frame 12 s t := by
  let pstate := (AddWithCarry32 ((reg s 11).truncate 32) (~~~(45#32)) true).2
  let b := (s.setPState pstate).setPC (sitePC base 33)
  obtain ⟨rb, cb⟩ := step_32 start
  have frameB : Frame 12 s b := Frame.flag _ _ _ _
  have condition : ConditionHolds .EQ b.pstate = decide (byte = 45#8) := by
    change ConditionHolds .EQ pstate = _
    unfold pstate
    rw [known, widen_twice]
    exact taken_equal (target := 45#8)
  by_cases good : byte = 45#8
  · have flag : ConditionHolds .EQ b.pstate = true := by
      change ConditionHolds .EQ b.pstate = _
      rw [condition]
      simp [good]
    obtain ⟨rt, ct⟩ := branch cb 19 34
      .EQ (-56) rfl rfl rfl true flag
    refine ⟨b.setPC (sitePC base 19), ?_, ?_, frameB.trans (Frame.pc _ _ _)⟩
    · simpa only [plainTrace,List.map_cons,List.map_nil] using rb.trans (rt)
    · rw [if_pos good]
      exact ct
  · have flag : ConditionHolds .EQ b.pstate = false := by
      change ConditionHolds .EQ b.pstate = _
      rw [condition]
      simp [good]
    obtain ⟨rt, ct⟩ := branch cb 19 34
      .EQ (-56) rfl rfl rfl false flag
    refine ⟨b.setPC (sitePC base 34), ?_, ?_, frameB.trans (Frame.pc _ _ _)⟩
    · simpa only [plainTrace,List.map_cons,List.map_nil] using rb.trans (rt)
    · rw [if_neg good]
      exact ct

private theorem check_underscore {base : Address} {s : State}
    (start : Cursor base 34 s) (byte : BitVec 8) (known : reg s 11 = byte.zeroExtend 64) :
    ∃ t, Retires base s (plainTrace base [136, 140]) t ∧
      Cursor base (if byte = 95#8 then 19 else 36) t ∧ Frame 12 s t := by
  let pstate := (AddWithCarry32 ((reg s 11).truncate 32) (~~~(95#32)) true).2
  let b := (s.setPState pstate).setPC (sitePC base 35)
  obtain ⟨rb, cb⟩ := step_34 start
  have frameB : Frame 12 s b := Frame.flag _ _ _ _
  have condition : ConditionHolds .EQ b.pstate = decide (byte = 95#8) := by
    change ConditionHolds .EQ pstate = _
    unfold pstate
    rw [known, widen_twice]
    exact taken_equal (target := 95#8)
  by_cases good : byte = 95#8
  · have flag : ConditionHolds .EQ b.pstate = true := by
      change ConditionHolds .EQ b.pstate = _
      rw [condition]
      simp [good]
    obtain ⟨rt, ct⟩ := branch cb 19 36
      .EQ (-64) rfl rfl rfl true flag
    refine ⟨b.setPC (sitePC base 19), ?_, ?_, frameB.trans (Frame.pc _ _ _)⟩
    · simpa only [plainTrace,List.map_cons,List.map_nil] using rb.trans (rt)
    · rw [if_pos good]
      exact ct
  · have flag : ConditionHolds .EQ b.pstate = false := by
      change ConditionHolds .EQ b.pstate = _
      rw [condition]
      simp [good]
    obtain ⟨rt, ct⟩ := branch cb 19 36
      .EQ (-64) rfl rfl rfl false flag
    refine ⟨b.setPC (sitePC base 36), ?_, ?_, frameB.trans (Frame.pc _ _ _)⟩
    · simpa only [plainTrace,List.map_cons,List.map_nil] using rb.trans (rt)
    · rw [if_neg good]
      exact ct

private theorem convert_upper {base : Address} {s : State}
    (start : Cursor base 53 s) (byte : BitVec 8) (known : reg s 10 = byte.zeroExtend 64) :
    ∃ t, Retires base s (plainTrace base [212, 216, 220]) t ∧
      Cursor base (if upper byte then 70 else 56) t ∧ Frame 11 s t ∧
      reg t 11 = (byte.zeroExtend 32 - 65#32).zeroExtend 64 := by
  let a := set s 11 (((reg s 10).truncate 32 - 65#32).zeroExtend 64) (sitePC base 54)
  obtain ⟨ra, ca⟩ := step_53 start
  have frameA : Frame 11 s a := Frame.set _ _ _ _ (by decide)
  let pstate := (AddWithCarry32 ((reg a 11).truncate 32) (~~~(26#32)) true).2
  let b := (a.setPState pstate).setPC (sitePC base 55)
  obtain ⟨rb, cb⟩ := step_54 ca
  have frameB : Frame 11 a b := Frame.flag _ _ _ _
  have compare : (reg a 11).truncate 32 = byte.zeroExtend 32 - 65#32 := by
    dsimp only [a]
    rw [reg_set_same _ _ _ _ (by decide), known, widen_twice]
    simp [BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le]
  have condition : ConditionHolds .CC b.pstate = decide (upper byte) := by
    change ConditionHolds .CC pstate = _
    unfold pstate
    rw [compare]
    exact taken_upper
  by_cases good : upper byte
  · have flag : ConditionHolds .CC b.pstate = true := by
      change ConditionHolds .CC b.pstate = _
      rw [condition]
      simp [good]
    obtain ⟨rt, ct⟩ := branch cb 70 56
      .CC (60) rfl rfl rfl true flag
    refine ⟨b.setPC (sitePC base 70), ?_, ?_, frameA.trans (frameB.trans (Frame.pc _ _ _)), ?_⟩
    · simpa only [plainTrace,List.map_cons,List.map_nil] using ra.trans (rb.trans (rt))
    · rw [if_pos good]
      exact ct
    · rw [reg_pc]
      dsimp only [b,a]
      simp (discharger := decide) only [reg_pc,reg_flags,reg_set_same,reg_set_other,known,widen_twice,
        BitVec.truncate,BitVec.zeroExtend,BitVec.setWidth_setWidth_of_le,BitVec.setWidth_eq]
  · have flag : ConditionHolds .CC b.pstate = false := by
      change ConditionHolds .CC b.pstate = _
      rw [condition]
      simp [good]
    obtain ⟨rt, ct⟩ := branch cb 70 56
      .CC (60) rfl rfl rfl false flag
    refine ⟨b.setPC (sitePC base 56), ?_, ?_, frameA.trans (frameB.trans (Frame.pc _ _ _)), ?_⟩
    · simpa only [plainTrace,List.map_cons,List.map_nil] using ra.trans (rb.trans (rt))
    · rw [if_neg good]
      exact ct
    · rw [reg_pc]
      dsimp only [b,a]
      simp (discharger := decide) only [reg_pc,reg_flags,reg_set_same,reg_set_other,known,widen_twice,
        BitVec.truncate,BitVec.zeroExtend,BitVec.setWidth_setWidth_of_le,BitVec.setWidth_eq]

private theorem convert_lower {base : Address} {s : State}
    (start : Cursor base 56 s) (byte : BitVec 8) (known : reg s 10 = byte.zeroExtend 64) :
    ∃ t, Retires base s (plainTrace base [224, 228, 232, 236]) t ∧
      Cursor base (if lower byte then 70 else 60) t ∧ Frame 11 s t ∧
      reg t 11 = ((byte.zeroExtend 32 - 97#32) + 26#32).zeroExtend 64 := by
  let a := set s 11 (((reg s 10).truncate 32 - 97#32).zeroExtend 64) (sitePC base 57)
  obtain ⟨ra, ca⟩ := step_56 start
  have frameA : Frame 11 s a := Frame.set _ _ _ _ (by decide)
  let pstate := (AddWithCarry32 ((reg a 11).truncate 32) (~~~(26#32)) true).2
  let b := (a.setPState pstate).setPC (sitePC base 58)
  obtain ⟨rb, cb⟩ := step_57 ca
  have frameB : Frame 11 a b := Frame.flag _ _ _ _
  have compare : (reg a 11).truncate 32 = byte.zeroExtend 32 - 97#32 := by
    dsimp only [a]
    rw [reg_set_same _ _ _ _ (by decide), known, widen_twice]
    simp [BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le]
  have condition : ConditionHolds .CC b.pstate = decide (lower byte) := by
    change ConditionHolds .CC pstate = _
    unfold pstate
    rw [compare]
    exact taken_lower
  let a' := set b 11 (((reg b 11).truncate 32 + 26#32).zeroExtend 64) (sitePC base 59)
  obtain ⟨rr, cr⟩ := step_58 cb
  have frameC : Frame 11 b a' := Frame.set _ _ _ _ (by decide)
  by_cases good : lower byte
  · have flag : ConditionHolds .CC a'.pstate = true := by
      change ConditionHolds .CC b.pstate = _
      rw [condition]
      simp [good]
    obtain ⟨rt, ct⟩ := branch cr 70 60
      .CC (44) rfl rfl rfl true flag
    refine ⟨a'.setPC (sitePC base 70), ?_, ?_, frameA.trans (frameB.trans (frameC.trans (Frame.pc _ _ _))), ?_⟩
    · simpa only [plainTrace,List.map_cons,List.map_nil] using ra.trans (rb.trans (rr.trans (rt)))
    · rw [if_pos good]
      exact ct
    · rw [reg_pc]
      dsimp only [a', b, a]
      simp (discharger := decide) only [reg_pc,reg_flags,reg_set_same,reg_set_other,known,widen_twice,
        BitVec.truncate,BitVec.zeroExtend,BitVec.setWidth_setWidth_of_le,BitVec.setWidth_eq]
  · have flag : ConditionHolds .CC a'.pstate = false := by
      change ConditionHolds .CC b.pstate = _
      rw [condition]
      simp [good]
    obtain ⟨rt, ct⟩ := branch cr 70 60
      .CC (44) rfl rfl rfl false flag
    refine ⟨a'.setPC (sitePC base 60), ?_, ?_, frameA.trans (frameB.trans (frameC.trans (Frame.pc _ _ _))), ?_⟩
    · simpa only [plainTrace,List.map_cons,List.map_nil] using ra.trans (rb.trans (rr.trans (rt)))
    · rw [if_neg good]
      exact ct
    · rw [reg_pc]
      dsimp only [a', b, a]
      simp (discharger := decide) only [reg_pc,reg_flags,reg_set_same,reg_set_other,known,widen_twice,
        BitVec.truncate,BitVec.zeroExtend,BitVec.setWidth_setWidth_of_le,BitVec.setWidth_eq]

private theorem convert_digit {base : Address} {s : State}
    (start : Cursor base 60 s) (byte : BitVec 8) (known : reg s 10 = byte.zeroExtend 64) :
    ∃ t, Retires base s (plainTrace base [240, 244, 248, 252]) t ∧
      Cursor base (if digit byte then 70 else 64) t ∧ Frame 11 s t ∧
      reg t 11 = ((byte.zeroExtend 32 - 48#32) + 52#32).zeroExtend 64 := by
  let a := set s 11 (((reg s 10).truncate 32 - 48#32).zeroExtend 64) (sitePC base 61)
  obtain ⟨ra, ca⟩ := step_60 start
  have frameA : Frame 11 s a := Frame.set _ _ _ _ (by decide)
  let pstate := (AddWithCarry32 ((reg a 11).truncate 32) (~~~(10#32)) true).2
  let b := (a.setPState pstate).setPC (sitePC base 62)
  obtain ⟨rb, cb⟩ := step_61 ca
  have frameB : Frame 11 a b := Frame.flag _ _ _ _
  have compare : (reg a 11).truncate 32 = byte.zeroExtend 32 - 48#32 := by
    dsimp only [a]
    rw [reg_set_same _ _ _ _ (by decide), known, widen_twice]
    simp [BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le]
  have condition : ConditionHolds .CC b.pstate = decide (digit byte) := by
    change ConditionHolds .CC pstate = _
    unfold pstate
    rw [compare]
    exact taken_digit
  let a' := set b 11 (((reg b 11).truncate 32 + 52#32).zeroExtend 64) (sitePC base 63)
  obtain ⟨rr, cr⟩ := step_62 cb
  have frameC : Frame 11 b a' := Frame.set _ _ _ _ (by decide)
  by_cases good : digit byte
  · have flag : ConditionHolds .CC a'.pstate = true := by
      change ConditionHolds .CC b.pstate = _
      rw [condition]
      simp [good]
    obtain ⟨rt, ct⟩ := branch cr 70 64
      .CC (28) rfl rfl rfl true flag
    refine ⟨a'.setPC (sitePC base 70), ?_, ?_, frameA.trans (frameB.trans (frameC.trans (Frame.pc _ _ _))), ?_⟩
    · simpa only [plainTrace,List.map_cons,List.map_nil] using ra.trans (rb.trans (rr.trans (rt)))
    · rw [if_pos good]
      exact ct
    · rw [reg_pc]
      dsimp only [a', b, a]
      simp (discharger := decide) only [reg_pc,reg_flags,reg_set_same,reg_set_other,known,widen_twice,
        BitVec.truncate,BitVec.zeroExtend,BitVec.setWidth_setWidth_of_le,BitVec.setWidth_eq]
  · have flag : ConditionHolds .CC a'.pstate = false := by
      change ConditionHolds .CC b.pstate = _
      rw [condition]
      simp [good]
    obtain ⟨rt, ct⟩ := branch cr 70 64
      .CC (28) rfl rfl rfl false flag
    refine ⟨a'.setPC (sitePC base 64), ?_, ?_, frameA.trans (frameB.trans (frameC.trans (Frame.pc _ _ _))), ?_⟩
    · simpa only [plainTrace,List.map_cons,List.map_nil] using ra.trans (rb.trans (rr.trans (rt)))
    · rw [if_neg good]
      exact ct
    · rw [reg_pc]
      dsimp only [a', b, a]
      simp (discharger := decide) only [reg_pc,reg_flags,reg_set_same,reg_set_other,known,widen_twice,
        BitVec.truncate,BitVec.zeroExtend,BitVec.setWidth_setWidth_of_le,BitVec.setWidth_eq]

private theorem convert_dash {base : Address} {s : State}
    (start : Cursor base 64 s) (byte : BitVec 8) (known : reg s 10 = byte.zeroExtend 64) :
    ∃ t, Retires base s (plainTrace base [256, 260, 264]) t ∧
      Cursor base (if byte = 45#8 then 70 else 67) t ∧ Frame 11 s t ∧
      reg t 11 = 62#64 := by
  let a := set s 11 (62#64) (sitePC base 65)
  obtain ⟨ra, ca⟩ := step_64 start
  have frameA : Frame 11 s a := Frame.set _ _ _ _ (by decide)
  let pstate := (AddWithCarry32 ((reg a 10).truncate 32) (~~~(45#32)) true).2
  let b := (a.setPState pstate).setPC (sitePC base 66)
  obtain ⟨rb, cb⟩ := step_65 ca
  have frameB : Frame 11 a b := Frame.flag _ _ _ _
  have condition : ConditionHolds .EQ b.pstate = decide (byte = 45#8) := by
    change ConditionHolds .EQ pstate = _
    unfold pstate
    rw [frameA.regs 10 (by decide) (by decide), known, widen_twice]
    exact taken_equal (target := 45#8)
  by_cases good : byte = 45#8
  · have flag : ConditionHolds .EQ b.pstate = true := by
      change ConditionHolds .EQ b.pstate = _
      rw [condition]
      simp [good]
    obtain ⟨rt, ct⟩ := branch cb 70 67
      .EQ (16) rfl rfl rfl true flag
    refine ⟨b.setPC (sitePC base 70), ?_, ?_, frameA.trans (frameB.trans (Frame.pc _ _ _)), ?_⟩
    · simpa only [plainTrace,List.map_cons,List.map_nil] using ra.trans (rb.trans (rt))
    · rw [if_pos good]
      exact ct
    · rw [reg_pc]
      dsimp only [b,a]
      simp (discharger := decide) only [reg_pc,reg_flags,reg_set_same,reg_set_other,known,widen_twice,
        BitVec.truncate,BitVec.zeroExtend,BitVec.setWidth_setWidth_of_le,BitVec.setWidth_eq]
  · have flag : ConditionHolds .EQ b.pstate = false := by
      change ConditionHolds .EQ b.pstate = _
      rw [condition]
      simp [good]
    obtain ⟨rt, ct⟩ := branch cb 70 67
      .EQ (16) rfl rfl rfl false flag
    refine ⟨b.setPC (sitePC base 67), ?_, ?_, frameA.trans (frameB.trans (Frame.pc _ _ _)), ?_⟩
    · simpa only [plainTrace,List.map_cons,List.map_nil] using ra.trans (rb.trans (rt))
    · rw [if_neg good]
      exact ct
    · rw [reg_pc]
      dsimp only [b,a]
      simp (discharger := decide) only [reg_pc,reg_flags,reg_set_same,reg_set_other,known,widen_twice,
        BitVec.truncate,BitVec.zeroExtend,BitVec.setWidth_setWidth_of_le,BitVec.setWidth_eq]

private theorem convert_underscore {base : Address} {s : State}
    (start : Cursor base 67 s) (byte : BitVec 8) (known : reg s 10 = byte.zeroExtend 64) :
    ∃ t, Retires base s (plainTrace base [268, 272, 276]) t ∧
      Cursor base (if byte = 95#8 then 70 else 84) t ∧ Frame 11 s t ∧
      reg t 11 = 63#64 := by
  let a := set s 11 (63#64) (sitePC base 68)
  obtain ⟨ra, ca⟩ := step_67 start
  have frameA : Frame 11 s a := Frame.set _ _ _ _ (by decide)
  let pstate := (AddWithCarry32 ((reg a 10).truncate 32) (~~~(95#32)) true).2
  let b := (a.setPState pstate).setPC (sitePC base 69)
  obtain ⟨rb, cb⟩ := step_68 ca
  have frameB : Frame 11 a b := Frame.flag _ _ _ _
  have condition : ConditionHolds .NE b.pstate = decide (¬(byte = 95#8)) := by
    change ConditionHolds .NE pstate = _
    unfold pstate
    rw [frameA.regs 10 (by decide) (by decide), known, widen_twice]
    exact taken_ne (target := 95#8)
  by_cases good : byte = 95#8
  · have flag : ConditionHolds .NE b.pstate = false := by
      change ConditionHolds .NE b.pstate = _
      rw [condition]
      simp [good]
    obtain ⟨rt, ct⟩ := branch cb 84 70
      .NE (60) rfl rfl rfl false flag
    refine ⟨b.setPC (sitePC base 70), ?_, ?_, frameA.trans (frameB.trans (Frame.pc _ _ _)), ?_⟩
    · simpa only [plainTrace,List.map_cons,List.map_nil] using ra.trans (rb.trans (rt))
    · rw [if_pos good]
      exact ct
    · rw [reg_pc]
      dsimp only [b,a]
      simp (discharger := decide) only [reg_pc,reg_flags,reg_set_same,reg_set_other,known,widen_twice,
        BitVec.truncate,BitVec.zeroExtend,BitVec.setWidth_setWidth_of_le,BitVec.setWidth_eq]
  · have flag : ConditionHolds .NE b.pstate = true := by
      change ConditionHolds .NE b.pstate = _
      rw [condition]
      simp [good]
    obtain ⟨rt, ct⟩ := branch cb 84 70
      .NE (60) rfl rfl rfl true flag
    refine ⟨b.setPC (sitePC base 84), ?_, ?_, frameA.trans (frameB.trans (Frame.pc _ _ _)), ?_⟩
    · simpa only [plainTrace,List.map_cons,List.map_nil] using ra.trans (rb.trans (rt))
    · rw [if_neg good]
      exact ct
    · rw [reg_pc]
      dsimp only [b,a]
      simp (discharger := decide) only [reg_pc,reg_flags,reg_set_same,reg_set_other,known,widen_twice,
        BitVec.truncate,BitVec.zeroExtend,BitVec.setWidth_setWidth_of_le,BitVec.setWidth_eq]

private theorem sextet_value (byte : BitVec 8) (origin extra : Nat)
    (originSmall : origin < 2^32) (extraSmall : extra < 2^32)
    (within : origin ≤ byte.toNat) (six : byte.toNat - origin + extra < 64) :
    (((byte.zeroExtend 32 - BitVec.ofNat 32 origin) + BitVec.ofNat 32 extra).zeroExtend 64) =
      (BitVec.ofNat 6 (byte.toNat - origin + extra)).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  have size := byte.isLt
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem validate_class {s : State} {base : Address}
    (start : Cursor base 23 s) (byte : BitVec 8) (known : reg s 11 = byte.zeroExtend 64) :
    ∃ t, Retires base s (validationClassTrace base byte) t ∧
      Cursor base (if (alphabet byte).isSome then 19 else 84) t ∧
      t.mem = s.mem ∧ reg t 0 = reg s 0 ∧ reg t 1 = reg s 1 ∧ reg t 2 = reg s 2 ∧
      reg t 3 = reg s 3 ∧ reg t 10 = reg s 10 := by
  obtain ⟨a, ra, ca, fa⟩ := check_upper start byte known
  by_cases ha : upper byte
  · rw [if_pos ha] at ca
    have frame := fa
    refine ⟨a, ?_, ?_, frame.mem, frame.regs 0 (by decide) (by decide), frame.regs 1 (by decide) (by decide), frame.regs 2 (by decide) (by decide), frame.regs 3 (by decide) (by decide), frame.regs 10 (by decide) (by decide)⟩
    · simpa only [validationClassTrace, if_pos ha] using ra
    · have good : (alphabet byte).isSome = true := by simp [alphabet, ha]
      simpa only [good,if_true] using ca
  rw [if_neg ha] at ca
  have bytea : reg a 11 = byte.zeroExtend 64 := (fa.regs 11 (by decide) (by decide)).trans known
  obtain ⟨b, rb, cb, fb⟩ := check_lower ca byte bytea
  by_cases hb : lower byte
  · rw [if_pos hb] at cb
    have frame := fa.trans (fb)
    refine ⟨b, ?_, ?_, frame.mem, frame.regs 0 (by decide) (by decide), frame.regs 1 (by decide) (by decide), frame.regs 2 (by decide) (by decide), frame.regs 3 (by decide) (by decide), frame.regs 10 (by decide) (by decide)⟩
    · simpa only [validationClassTrace, if_neg ha, if_pos hb] using ra.trans (rb)
    · have good : (alphabet byte).isSome = true := by simp [alphabet, ha, hb]
      simpa only [good,if_true] using cb
  rw [if_neg hb] at cb
  have byteb : reg b 11 = byte.zeroExtend 64 := (fb.regs 11 (by decide) (by decide)).trans bytea
  obtain ⟨c, rc, cc, fc⟩ := check_digit cb byte byteb
  by_cases hc : digit byte
  · rw [if_pos hc] at cc
    have frame := fa.trans (fb.trans (fc))
    refine ⟨c, ?_, ?_, frame.mem, frame.regs 0 (by decide) (by decide), frame.regs 1 (by decide) (by decide), frame.regs 2 (by decide) (by decide), frame.regs 3 (by decide) (by decide), frame.regs 10 (by decide) (by decide)⟩
    · simpa only [validationClassTrace, if_neg ha, if_neg hb, if_pos hc] using ra.trans (rb.trans (rc))
    · have good : (alphabet byte).isSome = true := by simp [alphabet, ha, hb, hc]
      simpa only [good,if_true] using cc
  rw [if_neg hc] at cc
  have bytec : reg c 11 = byte.zeroExtend 64 := (fc.regs 11 (by decide) (by decide)).trans byteb
  obtain ⟨d, rd, cd, fd⟩ := check_dash cc byte bytec
  by_cases hd : byte = 45#8
  · rw [if_pos hd] at cd
    have frame := fa.trans (fb.trans (fc.trans (fd)))
    refine ⟨d, ?_, ?_, frame.mem, frame.regs 0 (by decide) (by decide), frame.regs 1 (by decide) (by decide), frame.regs 2 (by decide) (by decide), frame.regs 3 (by decide) (by decide), frame.regs 10 (by decide) (by decide)⟩
    · simpa only [validationClassTrace, if_neg ha, if_neg hb, if_neg hc, if_pos hd] using ra.trans (rb.trans (rc.trans (rd)))
    · have good : (alphabet byte).isSome = true := by rw [alphabet, if_neg ha, if_neg hb, if_neg hc, if_pos hd]; rfl
      simpa only [good,if_true] using cd
  rw [if_neg hd] at cd
  have byted : reg d 11 = byte.zeroExtend 64 := (fd.regs 11 (by decide) (by decide)).trans bytec
  obtain ⟨e, re, ce, fe⟩ := check_underscore cd byte byted
  by_cases he : byte = 95#8
  · rw [if_pos he] at ce
    have frame := fa.trans (fb.trans (fc.trans (fd.trans (fe))))
    refine ⟨e, ?_, ?_, frame.mem, frame.regs 0 (by decide) (by decide), frame.regs 1 (by decide) (by decide), frame.regs 2 (by decide) (by decide), frame.regs 3 (by decide) (by decide), frame.regs 10 (by decide) (by decide)⟩
    · simpa only [validationClassTrace, if_neg ha, if_neg hb, if_neg hc, if_neg hd, if_pos he] using ra.trans (rb.trans (rc.trans (rd.trans (re))))
    · have good : (alphabet byte).isSome = true := by rw [alphabet, if_neg ha, if_neg hb, if_neg hc, if_neg hd, if_pos he]; rfl
      simpa only [good,if_true] using ce
  rw [if_neg he] at ce
  have tail : Retires base e [plain base 144] (e.setPC (sitePC base 84)) := by
    apply jumped ce _ rfl
    change e.setPC (e.pc + 192#64) = _
    rw [ce.pc]
    exact congrArg e.setPC (site_add base 36 84 192#64 rfl)
  have frame := fa.trans (fb.trans (fc.trans (fd.trans (fe))))
  have bad : (alphabet byte).isSome = false := by simp [alphabet, ha,hb,hc,hd,he]
  refine ⟨e.setPC (sitePC base 84), ?_, ?_, frame.mem, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [validationClassTrace,if_neg ha,if_neg hb,if_neg hc,if_neg hd,if_neg he] using
      ra.trans (rb.trans (rc.trans (rd.trans (re.trans tail))))
  · simp only [bad, Bool.false_eq_true, if_false]
    exact ⟨ce.loaded,ce.running,rfl⟩
  all_goals
    rw [reg_pc]
    exact frame.regs _ (by decide) (by decide)

theorem decode_class {s : State} {base : Address}
    (start : Cursor base 53 s) (byte : BitVec 8) (known : reg s 10 = byte.zeroExtend 64)
    (value : BitVec 6) (valid : alphabet byte = some value) :
    ∃ t, Retires base s (decodingClassTrace base byte) t ∧
      Cursor base 70 t ∧ t.mem = s.mem ∧ reg t 11 = value.zeroExtend 64 ∧
      reg t 0 = reg s 0 ∧ reg t 1 = reg s 1 ∧ reg t 2 = reg s 2 ∧
      reg t 3 = reg s 3 ∧ reg t 4 = reg s 4 ∧ reg t 5 = reg s 5 ∧ reg t 6 = reg s 6 := by
  obtain ⟨a, ra, ca, fa, va⟩ := convert_upper start byte known
  by_cases ha : upper byte
  · rw [if_pos ha] at ca
    have frame := fa
    refine ⟨a, ?_, ca, frame.mem, ?_, frame.regs 0 (by decide) (by decide), frame.regs 1 (by decide) (by decide), frame.regs 2 (by decide) (by decide), frame.regs 3 (by decide) (by decide), frame.regs 4 (by decide) (by decide), frame.regs 5 (by decide) (by decide), frame.regs 6 (by decide) (by decide)⟩
    · simpa only [decodingClassTrace, if_pos ha] using ra
    · have eq : BitVec.ofNat 6 (byte.toNat - 65 + 0) = value := by
        simpa [alphabet, ha] using valid
      rw [← eq]
      unfold upper at ha
      have h := sextet_value byte 65 0 (by decide) (by decide) (by omega) (by omega)
      exact va.trans (by simpa only [BitVec.add_zero] using h)
  rw [if_neg ha] at ca
  have bytea : reg a 10 = byte.zeroExtend 64 := (fa.regs 10 (by decide) (by decide)).trans known
  obtain ⟨b, rb, cb, fb, vb⟩ := convert_lower ca byte bytea
  by_cases hb : lower byte
  · rw [if_pos hb] at cb
    have frame := fa.trans (fb)
    refine ⟨b, ?_, cb, frame.mem, ?_, frame.regs 0 (by decide) (by decide), frame.regs 1 (by decide) (by decide), frame.regs 2 (by decide) (by decide), frame.regs 3 (by decide) (by decide), frame.regs 4 (by decide) (by decide), frame.regs 5 (by decide) (by decide), frame.regs 6 (by decide) (by decide)⟩
    · simpa only [decodingClassTrace, if_neg ha, if_pos hb] using ra.trans (rb)
    · have eq : BitVec.ofNat 6 (byte.toNat - 97 + 26) = value := by
        simpa [alphabet, ha, hb] using valid
      rw [← eq]
      unfold lower at hb
      have h := sextet_value byte 97 26 (by decide) (by decide) (by omega) (by omega)
      exact vb.trans (by simpa only [BitVec.add_zero] using h)
  rw [if_neg hb] at cb
  have byteb : reg b 10 = byte.zeroExtend 64 := (fb.regs 10 (by decide) (by decide)).trans bytea
  obtain ⟨c, rc, cc, fc, vc⟩ := convert_digit cb byte byteb
  by_cases hc : digit byte
  · rw [if_pos hc] at cc
    have frame := fa.trans (fb.trans (fc))
    refine ⟨c, ?_, cc, frame.mem, ?_, frame.regs 0 (by decide) (by decide), frame.regs 1 (by decide) (by decide), frame.regs 2 (by decide) (by decide), frame.regs 3 (by decide) (by decide), frame.regs 4 (by decide) (by decide), frame.regs 5 (by decide) (by decide), frame.regs 6 (by decide) (by decide)⟩
    · simpa only [decodingClassTrace, if_neg ha, if_neg hb, if_pos hc] using ra.trans (rb.trans (rc))
    · have eq : BitVec.ofNat 6 (byte.toNat - 48 + 52) = value := by
        simpa [alphabet, ha, hb, hc] using valid
      rw [← eq]
      unfold digit at hc
      have h := sextet_value byte 48 52 (by decide) (by decide) (by omega) (by omega)
      exact vc.trans (by simpa only [BitVec.add_zero] using h)
  rw [if_neg hc] at cc
  have bytec : reg c 10 = byte.zeroExtend 64 := (fc.regs 10 (by decide) (by decide)).trans byteb
  obtain ⟨d, rd, cd, fd, vd⟩ := convert_dash cc byte bytec
  by_cases hd : byte = 45#8
  · rw [if_pos hd] at cd
    have frame := fa.trans (fb.trans (fc.trans (fd)))
    refine ⟨d, ?_, cd, frame.mem, ?_, frame.regs 0 (by decide) (by decide), frame.regs 1 (by decide) (by decide), frame.regs 2 (by decide) (by decide), frame.regs 3 (by decide) (by decide), frame.regs 4 (by decide) (by decide), frame.regs 5 (by decide) (by decide), frame.regs 6 (by decide) (by decide)⟩
    · simpa only [decodingClassTrace, if_neg ha, if_neg hb, if_neg hc, if_pos hd] using ra.trans (rb.trans (rc.trans (rd)))
    · have eq : (62#6) = value := by
        rw [alphabet, if_neg ha, if_neg hb, if_neg hc, if_pos hd] at valid
        exact Option.some.inj valid
      subst value
      exact vd
  rw [if_neg hd] at cd
  have byted : reg d 10 = byte.zeroExtend 64 := (fd.regs 10 (by decide) (by decide)).trans bytec
  obtain ⟨e, re, ce, fe, ve⟩ := convert_underscore cd byte byted
  have he : byte = 95#8 := by
    by_cases positive : byte = 95#8
    · exact positive
    · simp [alphabet, ha, hb, hc, hd, positive] at valid
  rw [if_pos he] at ce
  have frame := fa.trans (fb.trans (fc.trans (fd.trans (fe))))
  refine ⟨e, ?_, ce, frame.mem, ?_, frame.regs 0 (by decide) (by decide), frame.regs 1 (by decide) (by decide), frame.regs 2 (by decide) (by decide), frame.regs 3 (by decide) (by decide), frame.regs 4 (by decide) (by decide), frame.regs 5 (by decide) (by decide), frame.regs 6 (by decide) (by decide)⟩
  · simpa only [decodingClassTrace, if_neg ha, if_neg hb, if_neg hc, if_neg hd] using ra.trans (rb.trans (rc.trans (rd.trans (re))))
  · have eq : (63#6) = value := by
      rw [alphabet, if_neg ha, if_neg hb, if_neg hc, if_neg hd, if_pos he] at valid
      exact Option.some.inj valid
    subst value
    exact ve

end Discv5.ENRTextDecode.ARM64
