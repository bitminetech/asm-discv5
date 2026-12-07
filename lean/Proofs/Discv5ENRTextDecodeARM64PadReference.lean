import Proofs.Discv5ENRTextDecodeARM64Pad
import Proofs.Discv5ENRTextDecodeARM64Entry
import Proofs.Discv5ENRTextEthLib

set_option linter.unusedSimpArgs false

namespace Discv5.ENRTextDecode.ARM64

open Arm64 Discv5.Baseline
open Discv5.ENRTextDecode.EthLibBridge (zeroUnused)

private theorem last_sextet (bytes : List (BitVec 8)) (sextets : List (BitVec 6))
    (parsed : bytes.mapM alphabet = some sextets) :
    sextets.getLast? = bytes.getLast?.bind alphabet := by
  induction bytes generalizing sextets with
  | nil =>
    have empty : [] = sextets := Option.some.inj parsed
    simp [← empty]
  | cons c cs ih =>
    simp only [List.mapM_cons] at parsed
    cases hc : alphabet c with
    | none => simp [hc] at parsed
    | some x =>
      cases hs : cs.mapM alphabet with
      | none => simp [hc, hs] at parsed
      | some xs =>
        have matched : x :: xs = sextets := by simpa [hc, hs] using parsed
        subst sextets
        cases cs with
        | nil =>
          have empty : [] = xs := Option.some.inj hs
          simp [← empty, hc]
        | cons rest tail =>
          cases xs with
          | nil =>
            have hlen := map_alphabet_length hs
            simp at hlen
          | cons y ys =>
            simpa only [List.getLast?_cons_cons] using ih (y :: ys) hs

private theorem canonical_last (sextets : List (BitVec 6)) :
    zeroUnused sextets ↔
      if sextets.length % 4 < 2 then True
      else ∃ last, sextets.getLast? = some last ∧
        last.toNat % (if sextets.length % 2 = 0 then 16 else 4) = 0 := by
  match sextets with
  | [] => simp [zeroUnused]
  | [_] => simp [zeroUnused]
  | [a, b] => simp [zeroUnused, List.getLast?_cons]
  | [a, b, c] => simp [zeroUnused, List.getLast?_cons]
  | a :: b :: c :: d :: tail =>
    have mod4 : (a :: b :: c :: d :: tail).length % 4 = tail.length % 4 := by
      simp only [List.length_cons]
      omega
    have mod2 : (a :: b :: c :: d :: tail).length % 2 = tail.length % 2 := by
      simp only [List.length_cons]
      omega
    rw [mod4, mod2]
    change zeroUnused tail ↔ _
    by_cases short : tail.length % 4 < 2
    · simpa [short] using canonical_last tail
    · cases tail with
      | nil => simp at short
      | cons e rest => simpa only [List.getLast?_cons_cons, if_neg short] using canonical_last (e :: rest)

theorem last_body_byte (s : State) (positive : 0 < bodyCount s) :
    (bodyBytes s).getLast? = some (s.mem.read8 (tailAddress (bodyStart s) (bodyCount s))) := by
  change (Discv5.Copy.ARM64.readBytes s.mem (bodyStart s) (bodyCount s)).getLast? = _
  have part := Discv5.Copy.ARM64.readBytes_append s.mem (bodyStart s) (bodyCount s - 1) 1
  rw [show bodyCount s - 1 + 1 = bodyCount s by omega] at part
  rw [part, List.getLast?_append]
  rfl

theorem pad_allows_iff {s : State} {sextets : List (BitVec 6)}
    (parsed : (bodyBytes s).mapM alphabet = some sextets) :
    padAllows s.mem (bodyStart s) (bodyCount s) ↔ zeroUnused sextets := by
  have len : sextets.length = bodyCount s :=
    (map_alphabet_length parsed).trans (Discv5.Copy.ARM64.readBytes_length _ _ _)
  rw [canonical_last, len]
  unfold padAllows
  by_cases full : bodyCount s % 4 < 2
  · simp [full]
  have pos : 0 < bodyCount s := by omega
  have last := last_body_byte s pos
  have value := last_sextet (bodyBytes s) sextets parsed
  rw [last] at value
  let b := s.mem.read8 (tailAddress (bodyStart s) (bodyCount s))
  have nonempty : sextets.getLast? ≠ none := by
    intro atLast
    have eq := List.getLast?_eq_none_iff.mp atLast
    rw [eq] at len
    simp at len
    omega
  cases h : alphabet b with
  | none => exact False.elim (nonempty (by simpa [b, h] using value))
  | some digit =>
    have lookup : sextets.getLast? = some digit := by simpa [b, h] using value
    have fit := subtype_rank b digit h (decide (bodyCount s % 2 = 0))
    by_cases even : bodyCount s % 2 = 0 <;> simpa [full, even, b, lookup] using fit

theorem outcome (s : State) :
    result s = if headerGood s then
        match (bodyBytes s).mapM alphabet with
        | none => .invalidText
        | some sextets =>
          if padAllows s.mem (bodyStart s) (bodyCount s) then
            if 24 + 3 * bodyCount s / 4 ≤ (size s).toNat
              then .decoded (groups sextets) else .smallBuffer
          else .invalidText
      else .invalidText := by
  unfold result
  rw [EthLibBridge.strict_reference_agrees]
  unfold EthLibBridge.replayReference
  rw [reference_payload]
  by_cases good : headerGood s
  · simp only [if_pos good]
    cases valid : (bodyBytes s).mapM alphabet with
    | none => rfl
    | some sextets =>
      have tailEq := pad_allows_iff valid
      by_cases pad : padAllows s.mem (bodyStart s) (bodyCount s)
      · simp only [pad, if_true, tailEq.mp pad]
        rw [groups_length, map_alphabet_length valid, show (bodyBytes s).length = bodyCount s
          from Discv5.Copy.ARM64.readBytes_length _ _ _]
      · have bad : ¬zeroUnused sextets := fun h => pad (tailEq.mpr h)
        simp [pad, bad]
  · simp [good]


end Discv5.ENRTextDecode.ARM64
