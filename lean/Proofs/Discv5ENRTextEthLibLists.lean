import Proofs.Discv5ENRTextEthLib
import Proofs.Discv5ENRTextDecode

namespace Discv5.ENRTextDecode.EthLibBridge

theorem last_sextet (bytes : List (BitVec 8)) (sextets : List (BitVec 6))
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

theorem canonical_last (sextets : List (BitVec 6)) :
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

end Discv5.ENRTextDecode.EthLibBridge
