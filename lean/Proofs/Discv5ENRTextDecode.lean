import Reference.Discv5ENRTextDecode

namespace Discv5.ENRTextDecode

/-- The streaming register keeps the low 64 bits of the concatenation. The
register window is larger than the most recent four sextets ever observed. -/
def push (value : BitVec 64) (sextet : BitVec 6) : BitVec 64 :=
  (value <<< 6) ||| sextet.zeroExtend 64

def stream (value : BitVec 64) (held : Nat) : List (BitVec 6) → List (BitVec 8)
  | [] => []
  | sextet :: rest =>
    let next := push value sextet
    let bits := held + 6
    if bits < 8 then stream next bits rest
    else ((next >>> (bits - 8)).truncate 8) :: stream next (bits - 8) rest

theorem groups_length (sextets : List (BitVec 6)) : (groups sextets).length = 3 * sextets.length / 4 := by
  induction sextets using groups.induct with
  | case1 a b c d rest ih =>
    simp only [groups, List.length_cons, ih]
    omega
  | case2 => simp [groups]
  | case3 => simp [groups]
  | case4 xs h₁ h₂ h₃ =>
    cases xs with
    | nil => rfl
    | cons h t =>
      cases t with
      | nil => simp [groups]
      | cons a t =>
        cases t with
        | nil => exact False.elim (h₃ h a rfl)
        | cons b t =>
          cases t with
          | nil => exact False.elim (h₂ h a b rfl)
          | cons c rest => exact False.elim (h₁ h a b c rest rfl)

theorem map_alphabet_length {bytes : List (BitVec 8)} {symbols : List (BitVec 6)}
    (encoded : bytes.mapM alphabet = some symbols) : symbols.length = bytes.length := by
  induction bytes generalizing symbols with
  | nil =>
    cases Option.some.inj encoded
    rfl
  | cons h t ih =>
    cases ch : alphabet h with
    | none => simp [List.mapM_cons, ch] at encoded
    | some a =>
      cases rest : t.mapM alphabet with
      | none => simp [List.mapM_cons, ch, rest] at encoded
      | some b =>
        have eq : a :: b = symbols := by simpa [List.mapM_cons, ch, rest] using encoded
        subst symbols
        simp [ih rest]

private theorem push_bit (value : BitVec 64) (a : BitVec 6) (i : Nat) (bound : i < 64) :
    (push value a).getLsbD i = if i < 6 then a.getLsbD i else value.getLsbD (i - 6) := by
  unfold push
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    bound, decide_true, Bool.true_and]
  by_cases small : i < 6
  · simp [small]
  · simp [small, BitVec.getLsbD_of_ge a i (Nat.le_of_not_gt small)]

private theorem quantum_first (value : BitVec 64) (a b : BitVec 6) :
    ((push (push value a) b >>> 4).truncate 8) = firstByte a b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [firstByte, BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
  rw [push_bit _ _ _ (by omega)]
  split
  · rfl
  · rw [push_bit _ _ _ (by omega), if_pos (by omega)]

private theorem quantum_second (value : BitVec 64) (a b c : BitVec 6) :
    ((push (push (push value a) b) c >>> 2).truncate 8) = secondByte b c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [secondByte, BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
  rw [push_bit _ _ _ (by omega)]
  split
  · rfl
  · rw [push_bit _ _ _ (by omega), if_pos (by omega)]

private theorem quantum_third (value : BitVec 64) (a b c d : BitVec 6) :
    (push (push (push (push value a) b) c) d).truncate 8 = thirdByte c d := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [thirdByte, BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_append]
  rw [push_bit _ _ _ (by omega)]
  split
  · rfl
  · rw [push_bit _ _ _ (by omega), if_pos (by omega)]

theorem stream_groups (sextets : List (BitVec 6)) (value : BitVec 64) :
    stream value 0 sextets = groups sextets := by
  induction sextets using groups.induct generalizing value with
  | case1 a b c d rest ih =>
    simp only [stream, groups, show 0 + 6 < 8 by decide, show ¬6 + 6 < 8 by decide,
      show ¬4 + 6 < 8 by decide, show ¬2 + 6 < 8 by decide, if_true, if_false]
    change ((push (push value a) b >>> 4).truncate 8) ::
      ((push (push (push value a) b) c >>> 2).truncate 8) ::
      (push (push (push (push value a) b) c) d).truncate 8 ::
      stream (push (push (push (push value a) b) c) d) 0 rest = _
    rw [quantum_first, quantum_second, quantum_third, ih]
  | case2 a b c =>
    change ((push (push value a) b >>> 4).truncate 8) ::
      ((push (push (push value a) b) c >>> 2).truncate 8) :: [] = _
    rw [quantum_first, quantum_second]
    rfl
  | case3 a b =>
    change [((push (push value a) b >>> 4).truncate 8)] = _
    rw [quantum_first]
    rfl
  | case4 xs h₁ h₂ h₃ =>
    cases xs with
    | nil => rfl
    | cons h t =>
      cases t with
      | nil => simp [groups,stream]
      | cons a t =>
        cases t with
        | nil => exact False.elim (h₃ h a rfl)
        | cons b t =>
          cases t with
          | nil => exact False.elim (h₂ h a b rfl)
          | cons c rest => exact False.elim (h₁ h a b c rest rfl)

theorem stream_length (sextets : List (BitVec 6)) (value : BitVec 64) (held : Nat)
    (small : held < 8) : (stream value held sextets).length = (held + 6 * sextets.length) / 8 := by
  induction sextets generalizing value held with
  | nil => simp [stream, Nat.div_eq_of_lt small]
  | cons a rest ih =>
    by_cases low : held + 6 < 8
    · simp only [stream, if_pos low, List.length_cons]
      rw [ih _ _ low]
      omega
    · simp only [stream, if_neg low, List.length_cons]
      rw [ih _ _ (by omega)]
      omega

end Discv5.ENRTextDecode
