import ImportedProofs.Discv5RLPDecode.Reference

namespace Discv5.ENRDecode
open Rlp.Reference

/-- The decoder's list and byte-string payload bounds are retained after
closing an open list, which only changes its subtree-count word. -/
def RowsWithin (input : ByteArray) (rows : Array Record) : Prop :=
  ∀ i < rows.size, (recordAt rows i).offset + (recordAt rows i).length ≤ input.size

private theorem rowsWithin_push {input : ByteArray} {rows : Array Record} {r : Record}
    (bounds : RowsWithin input rows) (fits : r.offset + r.length ≤ input.size) :
    RowsWithin input (rows.push r) := by
  intro i hi
  have atMost : i ≤ rows.size := by rw [Array.size_push] at hi; omega
  by_cases top : i = rows.size
  · subst i
    simpa [recordAt, Array.getElem?_push] using fits
  · have before : i < rows.size := by omega
    have eq : recordAt (rows.push r) i = recordAt rows i := by simp [recordAt, Array.getElem?_push, top]
    simpa only [eq] using bounds i before

private theorem rowsWithin_close {input : ByteArray} {rows : Array Record} {i : Nat}
    (bounds : RowsWithin input rows) :
    RowsWithin input (rows.modify i fun r => {r with items := rows.size - i}) := by
  intro j hj
  have before : j < rows.size := by simpa using hj
  by_cases same : j = i
  · subst j
    have haveRow : rows[i]? = some rows[i] := Array.getElem?_eq_getElem before
    have h := bounds i before
    simpa [recordAt, Array.getElem?_modify, haveRow] using h
  · have h := bounds j before
    simpa [recordAt, Array.getElem?_modify, Ne.symm same] using h

private theorem scan_rowsWithin (input : ByteArray) (cap pos limit : Nat) (bound : limit ≤ input.size)
    (openLists : List (Frame input.size)) (initial rows : Array Record)
    (within : RowsWithin input initial) (found : scan input cap pos limit bound openLists initial = .ok rows) :
    RowsWithin input rows := by
  rw [scan.eq_def] at found
  by_cases scanMore : pos < limit
  · simp only [dif_pos scanMore] at found
    cases parse : readHeader input pos limit scanMore bound openLists.isEmpty with
    | error e => simp [parse] at found
    | ok h =>
      simp only [parse] at found
      split at found
      · contradiction
      rcases h with ⟨kind, start, length, progress, inside, listProgress⟩
      have all := rowsWithin_push (r := ⟨kind, start, length, 1⟩) within (Nat.le_trans inside bound)
      cases kind
      · exact scan_rowsWithin input cap (start + length) limit bound openLists _ rows all found
      · exact scan_rowsWithin input cap start (start + length) (Nat.le_trans inside bound)
          (⟨initial.size, limit, bound⟩ :: openLists) _ rows all found
  · simp only [dif_neg scanMore] at found
    cases frames : openLists with
    | nil =>
      simp only [frames] at found
      cases found
      exact within
    | cons head rest =>
      exact scan_rowsWithin input cap pos head.stop head.bound rest _ rows (rowsWithin_close within) (by simpa only [frames] using found)
termination_by (input.size - pos, openLists.length)
decreasing_by
  · apply Prod.Lex.left
    omega
  · apply Prod.Lex.left
    have := listProgress rfl
    omega
  · rw [frames]
    apply Prod.Lex.right
    simp

theorem decode_rowsWithin {bytes : ByteArray} {rows : Array Record}
    (found : Discv5.RLPDecode.reference .enr bytes = .ok rows) : RowsWithin bytes rows := by
  unfold Discv5.RLPDecode.reference rlp_decode at found
  split at found
  · contradiction
  · exact scan_rowsWithin bytes _ _ _ _ [] #[] rows (by intro i hi; change i < 0 at hi; omega) found

end Discv5.ENRDecode
