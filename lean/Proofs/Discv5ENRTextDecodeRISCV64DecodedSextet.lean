import Proofs.Discv5ENRTextDecodeRISCV64DecodeSymbol

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)

def decodeUpper (s : Machine) (base : Address) (b : BitVec 8) :=
  AlphabetRange.upper.decodeState s base b

def decodeLower (s : Machine) (base : Address) (b : BitVec 8) :=
  AlphabetRange.lower.decodeState (decodeUpper s base b) base b

def decodeDigitLimit (s : Machine) (base : Address) (b : BitVec 8) :=
  linear (decodeLower s base b) .x28 10 (base+244#64)

def decodeDigit (s : Machine) (base : Address) (b : BitVec 8) :=
  AlphabetRange.digit.decodeState (decodeDigitLimit s base b) base b

def sextetState (s : Machine) (base : Address) (b : BitVec 8) :=
  if AlphabetRange.upper.accepts b then decodeUpper s base b
  else if AlphabetRange.lower.accepts b then lowerFinished (decodeLower s base b) base (BitVec.ofNat 64 (b.toNat - 97))
  else if AlphabetRange.digit.accepts b then digitFinished (decodeDigit s base b) base (BitVec.ofNat 64 (b.toNat - 48))
  else symbolDone (decodeDigit s base b) base b

structure SextetGrant (p : Placement) (s : Machine) (base : Address) (b : BitVec 8) : Prop where
  upper : DecodeRangeGrant .upper p s base b
  lower : ¬ AlphabetRange.upper.accepts b → DecodeRangeGrant .lower p (decodeUpper s base b) base b
  lowerAdjust : ¬ AlphabetRange.upper.accepts b → AlphabetRange.lower.accepts b →
    ExecutionBoundary p (decodeLower s base b) base
  lowerJump : ¬ AlphabetRange.upper.accepts b → AlphabetRange.lower.accepts b →
    ExecutionBoundary p (lowerAdjusted (decodeLower s base b) base (BitVec.ofNat 64 (b.toNat - 97))) base
  lowerZca : ¬ AlphabetRange.upper.accepts b → AlphabetRange.lower.accepts b →
    let stage := put (lowerAdjusted (decodeLower s base b) base (BitVec.ofNat 64 (b.toNat - 97))) .nextPC (base+274#64)
    (currentlyEnabled .Ext_Zca).run stage = .ok true stage
  aligned : Sail.BitVec.access (base+278#64) 0 = 0#1
  digitLimit : ¬ AlphabetRange.upper.accepts b → ¬ AlphabetRange.lower.accepts b →
    ExecutionBoundary p (decodeLower s base b) base
  digit : ¬ AlphabetRange.upper.accepts b → ¬ AlphabetRange.lower.accepts b →
    DecodeRangeGrant .digit p (decodeDigitLimit s base b) base b
  digitAdjust : ¬ AlphabetRange.upper.accepts b → ¬ AlphabetRange.lower.accepts b → AlphabetRange.digit.accepts b →
    ExecutionBoundary p (decodeDigit s base b) base
  symbol : ¬ AlphabetRange.upper.accepts b → ¬ AlphabetRange.lower.accepts b → ¬ AlphabetRange.digit.accepts b →
    DecodeSymbolGrant p (decodeDigit s base b) base b

theorem decoded_sextet {p : Placement} {s : Machine} {base : Address} {b : BitVec 8} {digit : BitVec 6}
    (h : SextetGrant p s base b) (valid : alphabet b = some digit) :
    let final := sextetState s base b
    (∃ n ≤ 12, RunsFor base n s final) ∧ GPR.x7.get final = some (digit.zeroExtend 64) ∧
      final.regs.get? .PC = some (base+278#64) := by
  dsimp only
  unfold sextetState
  have first := decode_range .upper h.upper
  by_cases hu : AlphabetRange.upper.accepts b
  · rw [if_pos hu]
    have value := decode_range_value .upper s base b hu
    have result := decoded_range_reference b 0 hu
    have eq : digit.zeroExtend 64 = BitVec.ofNat 64 (b.toNat-65) := by
      simpa [valid,AlphabetRange.origin,AlphabetRange.offset] using result
    have pc := decode_range_pc .upper s base b
    rw [if_pos hu] at pc
    exact ⟨⟨2,by decide,first⟩,eq.symm ▸ value,pc⟩
  rw [if_neg hu]
  have second := decode_range .lower (h.lower hu)
  let lower := decodeLower s base b
  have lowerPC := decode_range_pc .lower (decodeUpper s base b) base b
  by_cases hl : AlphabetRange.lower.accepts b
  · rw [if_pos hl]
    rw [if_pos hl] at lowerPC
    have value := decode_range_value .lower (decodeUpper s base b) base b hl
    have finished := finish_lower ⟨h.lowerAdjust hu hl,lowerPC⟩ value (h.lowerJump hu hl) h.aligned (h.lowerZca hu hl)
    have result := decoded_range_reference b 1 hl
    have eq : digit.zeroExtend 64 = BitVec.ofNat 64 (b.toNat-97) + 26#64 := by
      simpa [valid,AlphabetRange.origin,AlphabetRange.offset] using result
    refine ⟨⟨6,by decide,first.trans (second.trans finished)⟩,?_,read_put _ _ _⟩
    unfold lowerFinished
    rw [GPR.get_pc,GPR.get_next,GPR.get_next,eq]
    exact linear_get_same _ _ _ _ (by decide)
  rw [if_neg hl]
  rw [if_neg hl] at lowerPC
  have next : sitePC base 79 + BitVec.ofNat 64 (siteAt 79).encoding.width = base+244#64 := by
    change base + 242#64 + 2#64 = _
    rw [BitVec.add_assoc]
    rfl
  have limit : (retireWithin base).run lower = .ok true (decodeDigitLimit s base b) := by
    have step := addi_at 79 .x0 .x28 10 0 ⟨h.digitLimit hu hl,lowerPC⟩ rfl rfl
    dsimp only at step
    rw [next] at step
    exact step
  have third := decode_range .digit (h.digit hu hl)
  have ranges := (RunsFor.snoc (first.trans second) limit).trans third
  have dPC := decode_range_pc .digit (decodeDigitLimit s base b) base b
  by_cases hd : AlphabetRange.digit.accepts b
  · rw [if_pos hd]
    rw [if_pos hd] at dPC
    have value := decode_range_value .digit (decodeDigitLimit s base b) base b hd
    have finished := finish_digit ⟨h.digitAdjust hu hl hd,dPC⟩ value
    have result := decoded_range_reference b 2 hd
    have eq : digit.zeroExtend 64 = BitVec.ofNat 64 (b.toNat-48) + 52#64 := by
      simpa [valid,AlphabetRange.origin,AlphabetRange.offset] using result
    refine ⟨⟨8,by decide,ranges.trans finished⟩,?_,read_put _ _ _⟩
    rw [eq]
    exact linear_get_same _ _ _ _ (by decide)
  rw [if_neg hd]
  obtain ⟨⟨steps,bound,run⟩,r,pc⟩ := decode_symbol (h.symbol hu hl hd)
  have cases : b = 45#8 ∨ b = 95#8 := by
    have ok := (valid_alphabet b).mp (by rw [valid]; rfl)
    exact ok.elim (fun x => (hu x).elim) (fun x => x.elim (fun x => (hl x).elim)
      (fun x => x.elim (fun x => (hd x).elim) id))
  have sym : (if b = 45#8 then (62 : Address) else 63) = digit.zeroExtend 64 := by
    obtain e | e := cases
    · subst b
      change some (62#6) = some digit at valid
      have same := Option.some.inj valid
      subst digit
      rfl
    · subst b
      change some (63#6) = some digit at valid
      have same := Option.some.inj valid
      subst digit
      rfl
  rw [sym] at r
  exact ⟨⟨7 + steps,by omega,ranges.trans run⟩,r,pc⟩

private theorem symbol_memory (s : Machine) (base : Address) (b : BitVec 8) :
    (symbolDone s base b).mem = s.mem := by
  have m1 : (symbolDashValue s base).mem = s.mem := linear_memory s .x7 62 (base+256#64)
  have m2 : (symbolDashLiteral s base).mem = (symbolDashValue s base).mem :=
    linear_memory (symbolDashValue s base) .x17 45 (base+260#64)
  have m3 : (symbolBranch s base b).mem = (symbolDashLiteral s base).mem :=
    equal_memory 84 b (45#8) (18#13)
  have m4 : (symbolUnderscoreValue s base b).mem = (symbolBranch s base b).mem :=
    linear_memory (symbolBranch s base b) .x7 63 (base+268#64)
  unfold symbolDone
  split
  · exact m3.trans (m2.trans m1)
  · exact m4.trans (m3.trans (m2.trans m1))

theorem sextet_memory (s : Machine) (base : Address) (b : BitVec 8) :
    (sextetState s base b).mem = s.mem := by
  have m1 : (decodeUpper s base b).mem = s.mem := range_memory _ _ _ _ _ _ _ _
  have m2 : (decodeLower s base b).mem = (decodeUpper s base b).mem := range_memory _ _ _ _ _ _ _ _
  have m3 : (decodeDigitLimit s base b).mem = (decodeLower s base b).mem :=
    linear_memory (decodeLower s base b) .x28 10 (base+244#64)
  have m4 : (decodeDigit s base b).mem = (decodeDigitLimit s base b).mem := range_memory _ _ _ _ _ _ _ _
  unfold sextetState
  split
  · exact m1
  split
  · exact (linear_memory (decodeLower s base b) .x7 (BitVec.ofNat 64 (b.toNat - 97) + 26#64) (base+272#64)).trans (m2.trans m1)
  split
  · exact (linear_memory (decodeDigit s base b) .x7 (BitVec.ofNat 64 (b.toNat - 48) + 52#64) (base+278#64)).trans (m4.trans (m3.trans (m2.trans m1)))
  · exact (symbol_memory _ _ _).trans (m4.trans (m3.trans (m2.trans m1)))

def sextetTrace (base : Address) (byte : BitVec 8) : List PublicAccess :=
  pcEvents base [226,230] ++
    if AlphabetRange.upper.accepts byte then []
    else pcEvents base [234,238] ++
      if AlphabetRange.lower.accepts byte then pcEvents base [270,272]
      else pcEvents base [242,244,248] ++
        if AlphabetRange.digit.accepts byte then [pcEvent base 274]
        else decodeSymbolTrace base byte

def sextetByte (digit : BitVec 6) : BitVec 8 :=
  let n := digit.toNat
  BitVec.ofNat 8 (if n < 26 then n + 65 else if n < 52 then n + 71 else
    if n < 62 then n - 4 else if n = 62 then 45 else 95)

private theorem sextet_inverse_checked : ∀ byte : BitVec 8,
    (alphabet byte).map sextetByte = (alphabet byte).map (fun _ => byte) := by decide +kernel

theorem sextet_inverse {byte : BitVec 8} {digit : BitVec 6} (valid : alphabet byte = some digit) :
    sextetByte digit = byte := by
  have inverse := sextet_inverse_checked byte
  rw [valid] at inverse
  exact Option.some.inj inverse

theorem sextet_observed {p : Placement} {s : Machine} {base : Address} {b : BitVec 8}
    (h : SextetGrant p s base b) :
    ObservedSteps base s (sextetTrace base b) (sextetState s base b) := by
  have first := decode_range_observed .upper h.upper
  by_cases hu : AlphabetRange.upper.accepts b
  · simp only [sextetTrace,sextetState,if_pos hu,List.append_nil]
    exact first
  have second := decode_range_observed .lower (h.lower hu)
  let lower := decodeLower s base b
  have lowerPC := decode_range_pc .lower (decodeUpper s base b) base b
  by_cases hl : AlphabetRange.lower.accepts b
  · rw [if_pos hl] at lowerPC
    have value := decode_range_value .lower (decodeUpper s base b) base b hl
    have finished := finish_lower_observed ⟨h.lowerAdjust hu hl,lowerPC⟩ value
      (h.lowerJump hu hl) h.aligned (h.lowerZca hu hl)
    simp only [sextetTrace,sextetState,if_neg hu,if_pos hl]
    exact first.append (second.append finished)
  rw [if_neg hl] at lowerPC
  have next : sitePC base 79 + BitVec.ofNat 64 (siteAt 79).encoding.width = base+244#64 := by
    change base + 242#64 + 2#64 = _
    rw [BitVec.add_assoc]
    rfl
  have limit : (retireWithin base).run lower = .ok true (decodeDigitLimit s base b) := by
    have step := addi_at 79 .x0 .x28 10 0 ⟨h.digitLimit hu hl,lowerPC⟩ rfl rfl
    dsimp only at step
    rw [next] at step
    exact step
  have limitSeen := one_plain 79 (h.digitLimit hu hl) lowerPC limit rfl
  have third := decode_range_observed .digit (h.digit hu hl)
  have dPC := decode_range_pc .digit (decodeDigitLimit s base b) base b
  by_cases hd : AlphabetRange.digit.accepts b
  · rw [if_pos hd] at dPC
    have value := decode_range_value .digit (decodeDigitLimit s base b) base b hd
    have finished := finish_digit_observed ⟨h.digitAdjust hu hl hd,dPC⟩ value
    simp only [sextetTrace,sextetState,if_neg hu,if_neg hl,if_pos hd]
    exact first.append (second.append (limitSeen.append (third.append finished)))
  have symbol := (decode_symbol_observed (h.symbol hu hl hd)).1
  simp only [sextetTrace,sextetState,if_neg hu,if_neg hl,if_neg hd]
  exact first.append (second.append (limitSeen.append (third.append symbol)))

end Discv5.ENRTextDecode.RISCV64
