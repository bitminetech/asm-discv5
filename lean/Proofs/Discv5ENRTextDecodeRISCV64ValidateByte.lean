import Proofs.Discv5ENRTextDecodeRISCV64Validate

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)

/-- Instruction states for a single byte classifier starting at offset 128. -/
def beforeUpper (s : Machine) (base : Address) := ValidationConstant.upperLimit.state s base

def afterUpper (s : Machine) (base : Address) (b : BitVec 8) :=
  AlphabetRange.upper.after (beforeUpper s base) base b

def afterLower (s : Machine) (base : Address) (b : BitVec 8) :=
  AlphabetRange.lower.after (afterUpper s base b) base b

def beforeDigit (s : Machine) (base : Address) (b : BitVec 8) :=
  ValidationConstant.digitLimit.state (afterLower s base b) base

def afterDigit (s : Machine) (base : Address) (b : BitVec 8) :=
  AlphabetRange.digit.after (beforeDigit s base b) base b

def beforeDash (s : Machine) (base : Address) (b : BitVec 8) :=
  ValidationConstant.dash.state (afterDigit s base b) base

def afterDash (s : Machine) (base : Address) (b : BitVec 8) :=
  afterEqualTest (beforeDash s base b) base (symbolSite false) b (symbolByte false) (symbolDisp false)

def beforeUnderscore (s : Machine) (base : Address) (b : BitVec 8) :=
  ValidationConstant.underscore.state (afterDash s base b) base

def afterUnderscore (s : Machine) (base : Address) (b : BitVec 8) :=
  afterEqualTest (beforeUnderscore s base b) base (symbolSite true) b (symbolByte true) (symbolDisp true)

def classified (s : Machine) (base : Address) (b : BitVec 8) : Machine :=
  if AlphabetRange.upper.accepts b then afterUpper s base b
  else if AlphabetRange.lower.accepts b then afterLower s base b
  else if AlphabetRange.digit.accepts b then afterDigit s base b
  else if b = 45#8 then afterDash s base b
  else if b = 95#8 then afterUnderscore s base b
  else rejectedByte (afterUnderscore s base b) base

structure ClassifierGrant (p : Placement) (s : Machine) (base : Address) (b : BitVec 8) : Prop where
  start : Cursor p base ValidationConstant.upperLimit.site s
  upper : ValidateRangeGrant .upper p (beforeUpper s base) base b
  lower : ¬ AlphabetRange.upper.accepts b → ValidateRangeGrant .lower p (afterUpper s base b) base b
  digitConstant : ¬ AlphabetRange.upper.accepts b → ¬ AlphabetRange.lower.accepts b →
    Cursor p base ValidationConstant.digitLimit.site (afterLower s base b)
  digit : ¬ AlphabetRange.upper.accepts b → ¬ AlphabetRange.lower.accepts b →
    ValidateRangeGrant .digit p (beforeDigit s base b) base b
  dashConstant : ¬ AlphabetRange.upper.accepts b → ¬ AlphabetRange.lower.accepts b →
    ¬ AlphabetRange.digit.accepts b → Cursor p base ValidationConstant.dash.site (afterDigit s base b)
  dash : ¬ AlphabetRange.upper.accepts b → ¬ AlphabetRange.lower.accepts b →
    ¬ AlphabetRange.digit.accepts b → ValidateSymbolGrant false p (beforeDash s base b) base b
  underscoreConstant : ¬ AlphabetRange.upper.accepts b → ¬ AlphabetRange.lower.accepts b →
    ¬ AlphabetRange.digit.accepts b → b ≠ 45#8 →
    Cursor p base ValidationConstant.underscore.site (afterDash s base b)
  underscore : ¬ AlphabetRange.upper.accepts b → ¬ AlphabetRange.lower.accepts b →
    ¬ AlphabetRange.digit.accepts b → b ≠ 45#8 → ValidateSymbolGrant true p (beforeUnderscore s base b) base b
  invalid : ¬ AlphabetRange.upper.accepts b → ¬ AlphabetRange.lower.accepts b →
    ¬ AlphabetRange.digit.accepts b → b ≠ 45#8 → b ≠ 95#8 → Cursor p base 56 (afterUnderscore s base b)
  aligned : Sail.BitVec.access (base+326#64) 0 = 0#1
  compressed : let q := put (afterUnderscore s base b) .nextPC (base+174#64)
    (currentlyEnabled .Ext_Zca).run q = .ok true q

private theorem const_mem (k : ValidationConstant) (s : Machine) (base : Address) :
    (k.state s base).mem = s.mem := linear_memory _ _ _ _

/-- Character classification touches only the literal and comparison scratch registers. -/
theorem classified_keeps (s : Machine) (base : Address) (b : BitVec 8) (r : GPR)
    (r17 : r ≠ .x17) (r28 : r ≠ .x28) (r29 : r ≠ .x29) :
    r.get (classified s base b) = r.get s := by
  have s1 : r.get (beforeUpper s base) = r.get s := linear_get_other _ _ _ _ _ r29
  have s2 : r.get (afterUpper s base b) = r.get s :=
    (range_preserves _ _ _ _ _ _ _ r28).trans s1
  have s3 : r.get (afterLower s base b) = r.get s :=
    (range_preserves _ _ _ _ _ _ _ r28).trans s2
  have s4 : r.get (beforeDigit s base b) = r.get s :=
    (linear_get_other _ _ _ _ _ r29).trans s3
  have s5 : r.get (afterDigit s base b) = r.get s :=
    (range_preserves _ _ _ _ _ _ _ r28).trans s4
  have s6 : r.get (beforeDash s base b) = r.get s :=
    (linear_get_other _ _ _ _ _ r17).trans s5
  have s7 : r.get (afterDash s base b) = r.get s := (equal_keeps _ _ _ _ _).trans s6
  have s8 : r.get (beforeUnderscore s base b) = r.get s :=
    (linear_get_other _ _ _ _ _ r17).trans s7
  have s9 : r.get (afterUnderscore s base b) = r.get s := (equal_keeps _ _ _ _ _).trans s8
  unfold classified
  split
  · exact s2
  split
  · exact s3
  split
  · exact s5
  split
  · exact s7
  split
  · exact s9
  · simpa only [rejectedByte,GPR.get_pc,GPR.get_next] using s9

theorem classify_byte {p : Placement} {s : Machine} {base : Address} {b : BitVec 8}
    (grant : ClassifierGrant p s base b) :
    let final := classified s base b
    ∃ steps ≤ 13, RunsFor base steps s final ∧ final.mem = s.mem ∧
      final.regs.get? .PC = some (if (alphabet b).isSome then base+114#64 else base+326#64) := by
  dsimp only
  unfold classified
  have isValid := valid_alphabet b
  have enter := validate_constant .upperLimit grant.start
  obtain ⟨upperRun,upperMem,upperHit⟩ := validate_range .upper grant.upper
  have upperPath := (RunsFor.snoc (RunsFor.done s) enter).trans upperRun
  have upperMemory := upperMem.trans (const_mem .upperLimit s base)
  by_cases hu : AlphabetRange.upper.accepts b
  · rw [if_pos hu,if_pos (isValid.mpr (.inl hu))]
    exact ⟨3,by decide,upperPath,upperMemory,upperHit hu⟩
  rw [if_neg hu]
  obtain ⟨lowerRun,lowerMem,lowerHit⟩ := validate_range .lower (grant.lower hu)
  have lowerPath := upperPath.trans lowerRun
  have lowerMemory := lowerMem.trans upperMemory
  by_cases hl : AlphabetRange.lower.accepts b
  · rw [if_pos hl,if_pos (isValid.mpr (.inr (.inl hl)))]
    exact ⟨5,by decide,lowerPath,lowerMemory,lowerHit hl⟩
  rw [if_neg hl]
  have digitConstant := validate_constant .digitLimit (grant.digitConstant hu hl)
  obtain ⟨digitRun,digitMem,digitHit⟩ := validate_range .digit (grant.digit hu hl)
  have digitPath := (RunsFor.snoc lowerPath digitConstant).trans digitRun
  have digitMemory := digitMem.trans ((const_mem .digitLimit _ _).trans lowerMemory)
  by_cases hd : AlphabetRange.digit.accepts b
  · rw [if_pos hd,if_pos (isValid.mpr (.inr (.inr (.inl hd))))]
    exact ⟨8,by decide,digitPath,digitMemory,digitHit hd⟩
  rw [if_neg hd]
  have dashConstant := validate_constant .dash (grant.dashConstant hu hl hd)
  obtain ⟨dashRun,dashMem,dashHit⟩ := validate_symbol false (grant.dash hu hl hd)
  have dashPath := (RunsFor.snoc digitPath dashConstant).trans dashRun
  have dashMemory := dashMem.trans ((const_mem .dash _ _).trans digitMemory)
  by_cases hDash : b = 45#8
  · rw [if_pos hDash,if_pos (isValid.mpr (.inr (.inr (.inr (.inl hDash)))))]
    exact ⟨10,by decide,dashPath,dashMemory,dashHit hDash⟩
  rw [if_neg hDash]
  have underscoreConstant := validate_constant .underscore (grant.underscoreConstant hu hl hd hDash)
  obtain ⟨underscoreRun,underscoreMem,underscoreHit⟩ := validate_symbol true (grant.underscore hu hl hd hDash)
  have underscorePath := (RunsFor.snoc dashPath underscoreConstant).trans underscoreRun
  have underscoreMemory := underscoreMem.trans ((const_mem .underscore _ _).trans dashMemory)
  by_cases hUnderscore : b = 95#8
  · rw [if_pos hUnderscore,if_pos (isValid.mpr (.inr (.inr (.inr (.inr hUnderscore)))))]
    exact ⟨12,by decide,underscorePath,underscoreMemory,underscoreHit hUnderscore⟩
  have fail : ¬ (alphabet b).isSome = true :=
    fun h => (isValid.mp h).elim hu (fun h => h.elim hl (fun h => h.elim hd (fun h => h.elim hDash hUnderscore)))
  rw [if_neg hUnderscore,if_neg fail]
  have reject := validate_reject (grant.invalid hu hl hd hDash hUnderscore) grant.aligned grant.compressed
  exact ⟨13,by decide,.snoc underscorePath reject,underscoreMemory,read_put _ _ _⟩

def validationClassTrace (base : Address) (byte : BitVec 8) : List PublicAccess :=
  pcEvents base [128,130,134] ++
    if AlphabetRange.upper.accepts byte then []
    else pcEvents base [138,142] ++
      if AlphabetRange.lower.accepts byte then []
      else pcEvents base [146,148,152] ++
        if AlphabetRange.digit.accepts byte then []
        else pcEvents base [156,160] ++
          if byte = 45#8 then []
          else pcEvents base [164,168] ++
            if byte = 95#8 then [] else [pcEvent base 172]

theorem classify_byte_observed {p : Placement} {s : Machine} {base : Address} {b : BitVec 8}
    (grant : ClassifierGrant p s base b) :
    ObservedSteps base s (validationClassTrace base b) (classified s base b) := by
  have start := validate_constant_observed .upperLimit grant.start
  have upper := (validate_range_observed .upper grant.upper).1
  have upperPath := start.append upper
  by_cases hu : AlphabetRange.upper.accepts b
  · simp only [validationClassTrace,classified,if_pos hu,List.append_nil]
    exact upperPath
  have lower := (validate_range_observed .lower (grant.lower hu)).1
  have lowerPath := upperPath.append lower
  by_cases hl : AlphabetRange.lower.accepts b
  · simp only [validationClassTrace,classified,if_neg hu,if_pos hl,List.append_nil]
    exact lowerPath
  have digitBefore := validate_constant_observed .digitLimit (grant.digitConstant hu hl)
  have digit := (validate_range_observed .digit (grant.digit hu hl)).1
  have digitPath := lowerPath.append (digitBefore.append digit)
  by_cases hd : AlphabetRange.digit.accepts b
  · simp only [validationClassTrace,classified,if_neg hu,if_neg hl,if_pos hd,List.append_nil]
    exact digitPath
  have dashBefore := validate_constant_observed .dash (grant.dashConstant hu hl hd)
  have dash := (validate_symbol_observed false (grant.dash hu hl hd)).1
  have dashPath := digitPath.append (dashBefore.append dash)
  by_cases hDash : b = 45#8
  · simp only [validationClassTrace,classified,if_neg hu,if_neg hl,if_neg hd,if_pos hDash,List.append_nil]
    exact dashPath
  have underscoreBefore := validate_constant_observed .underscore (grant.underscoreConstant hu hl hd hDash)
  have underscore := (validate_symbol_observed true (grant.underscore hu hl hd hDash)).1
  have underscorePath := dashPath.append (underscoreBefore.append underscore)
  by_cases hUnderscore : b = 95#8
  · simp only [validationClassTrace,classified,if_neg hu,if_neg hl,if_neg hd,if_neg hDash,if_pos hUnderscore,List.append_nil]
    exact underscorePath
  have reject := validate_reject_observed (grant.invalid hu hl hd hDash hUnderscore) grant.aligned grant.compressed
  have failed := underscorePath.append reject
  simp only [validationClassTrace,classified,if_neg hu,if_neg hl,if_neg hd,if_neg hDash,if_neg hUnderscore]
  exact failed

end Discv5.ENRTextDecode.RISCV64
