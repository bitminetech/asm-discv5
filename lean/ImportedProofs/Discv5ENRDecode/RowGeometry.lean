import ImportedProofs.Discv5ENRDecode.PairRowBounds
import RlpProofs.Decoder

namespace Discv5.ENRDecode

open Rlp.Reference

def payloadFields (r : Record) : Kind × Nat × Nat :=
  (r.kind, r.offset, r.length)

private theorem scan_retainsPayload (input : ByteArray) (cap pos limit : Nat)
    (bound : limit ≤ input.size) (frames : List (Frame input.size)) (before after : Array Record)
    (result : scan input cap pos limit bound frames before = .ok after) {i : Nat}
    (inside : i < before.size) :
    payloadFields (recordAt after i) = payloadFields (recordAt before i) := by
  rw [scan.eq_def] at result
  by_cases active : pos < limit
  · simp only [dif_pos active] at result
    cases read : readHeader input pos limit active bound frames.isEmpty with
    | error error => simp [read] at result
    | ok head =>
      simp only [read] at result
      split at result
      · contradiction
      let row : Record := ⟨head.kind, head.start, head.length, 1⟩
      have still : i < (before.push row).size := by simp; omega
      have same : recordAt (before.push row) i = recordAt before i := by
        simp [recordAt, Array.getElem?_push, Nat.ne_of_lt inside]
      split at result
      next kind => exact (scan_retainsPayload input cap (head.start + head.length) limit bound frames
          (before.push row) after result still).trans (congrArg payloadFields same)
      next kind => exact (scan_retainsPayload input cap head.start (head.start + head.length)
          (Nat.le_trans head.inside bound) (⟨before.size, limit, bound⟩ :: frames)
          (before.push row) after result still).trans (congrArg payloadFields same)
  · simp only [dif_neg active] at result
    cases saved : frames with
    | nil =>
      simp only [saved] at result
      cases result
      rfl
    | cons frame rest =>
      let updated := before.modify frame.index fun r => { r with items := before.size - frame.index }
      have still : i < updated.size := by simpa [updated] using inside
      have same : payloadFields (recordAt updated i) = payloadFields (recordAt before i) := by
        by_cases last : i = frame.index
        · subst i
          simp [updated, recordAt, Array.getElem?_modify, Array.getElem?_eq_getElem inside, payloadFields]
        · simp [updated, recordAt, Array.getElem?_modify, Ne.symm last]
      exact (scan_retainsPayload input cap pos frame.stop frame.bound rest updated after
        (by simpa only [saved] using result) still).trans same
termination_by (input.size - pos, frames.length)
decreasing_by
  · have := head.progress
    have := head.inside
    exact Prod.Lex.left _ _ (by omega)
  · have := head.listProgress (by assumption)
    have := head.inside
    exact Prod.Lex.left _ _ (by omega)
  · rw [saved]
    exact Prod.Lex.right _ (by simp)

theorem decodedRootExtent {wire : ByteArray} {rows : Array Record}
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows) :
    (recordAt rows 0).offset + (recordAt rows 0).length = wire.size := by
  unfold Discv5.RLPDecode.reference rlp_decode at parsed
  split at parsed
  · contradiction
  next nonempty =>
    rw [scan.eq_def] at parsed
    have active : 0 < wire.size := by omega
    simp only [dif_pos active, List.isEmpty_nil] at parsed
    cases read : readHeader wire 0 wire.size active (Nat.le_refl _) true with
    | error error => simp [read] at parsed
    | ok head =>
      simp only [read] at parsed
      split at parsed
      · contradiction
      let row : Record := ⟨head.kind, head.start, head.length, 1⟩
      let initialRows := (#[] : Array Record).push row
      have inside : 0 < initialRows.size := by simp [initialRows]
      have fields : payloadFields (recordAt rows 0) = payloadFields (recordAt initialRows 0) := by
        split at parsed
        · exact scan_retainsPayload wire _ _ _ _ [] initialRows rows parsed inside
        · exact scan_retainsPayload wire _ _ _ _ [⟨0, wire.size, Nat.le_refl _⟩] initialRows rows parsed inside
      have start := congrArg (fun f : Kind × Nat × Nat => f.2.1) fields
      have length := congrArg (fun f : Kind × Nat × Nat => f.2.2) fields
      simp [payloadFields, initialRows, row, recordAt] at start length
      unfold recordAt
      rw [start, length]
      exact readHeader_root_end read

private theorem scan_sizeProgress (input : ByteArray) (cap pos limit : Nat)
    (bound : limit ≤ input.size) (frames : List (Frame input.size)) (before after : Array Record)
    (result : scan input cap pos limit bound frames before = .ok after) {slack : Nat}
    (progress : before.size + slack ≤ pos) (posBound : pos ≤ input.size) :
    after.size + slack ≤ input.size := by
  rw [scan.eq_def] at result
  by_cases active : pos < limit
  · simp only [dif_pos active] at result
    cases read : readHeader input pos limit active bound frames.isEmpty with
    | error reason => simp [read] at result
    | ok head =>
      simp only [read] at result
      split at result
      · contradiction
      split at result
      · exact scan_sizeProgress input cap _ _ _ _ _ after result
          (by simp only [Array.size_push]; have := head.progress; omega)
          (Nat.le_trans head.inside bound)
      next kind =>
        exact scan_sizeProgress input cap _ _ _ _ _ after result
          (by simp only [Array.size_push]; have := head.listProgress kind; omega)
          (by have := head.inside; omega)
  · simp only [dif_neg active] at result
    cases saved : frames with
    | nil =>
      simp only [saved] at result
      cases result
      omega
    | cons frame rest =>
      exact scan_sizeProgress input cap pos frame.stop frame.bound rest _ after
        (by simpa only [saved] using result)
        (by simpa only [Array.size_modify] using progress) posBound
termination_by (input.size - pos, frames.length)
decreasing_by
  · have := head.progress
    have := head.inside
    exact Prod.Lex.left _ _ (by omega)
  · have := head.listProgress (by assumption)
    have := head.inside
    exact Prod.Lex.left _ _ (by omega)
  · rw [saved]
    exact Prod.Lex.right _ (by simp)

private theorem finishHeader_start_ge {wire pos limit width len bound kind root head}
    (accepted : finishHeader wire pos limit width len bound kind root = .ok head) :
    pos ≤ head.start := by
  unfold finishHeader at accepted
  dsimp only at accepted
  split at accepted
  · split at accepted
    · contradiction
    · split at accepted
      · contradiction
      · split at accepted
        · split at accepted
          · contradiction
          · cases accepted
            change pos ≤ pos + 1 + width; omega
        · cases accepted
          change pos ≤ pos + 1 + width; omega
  · contradiction

private theorem readHeader_start_ge {wire pos limit here bound root head}
    (accepted : readHeader wire pos limit here bound root = .ok head) :
    pos ≤ head.start := by
  unfold readHeader at accepted
  dsimp only at accepted
  split at accepted
  · split at accepted
    · contradiction
    · cases accepted
      exact Nat.le_refl _
  · split at accepted
    · split at accepted
      · exact finishHeader_start_ge accepted
      · split at accepted
        · contradiction
        · split at accepted
          · contradiction
          · exact finishHeader_start_ge accepted
    · contradiction

private theorem scan_sizeAtEnd (input : ByteArray) (cap limit : Nat)
    (bound : limit ≤ input.size) (frames : List (Frame input.size)) (before after : Array Record)
    (result : scan input cap input.size limit bound frames before = .ok after) :
    after.size = before.size := by
  rw [scan.eq_def, dif_neg (by omega : ¬ input.size < limit)] at result
  cases frames with
  | nil =>
    cases result
    rfl
  | cons frame tail =>
    exact (scan_sizeAtEnd input cap frame.stop frame.bound tail _ after result).trans (by simp)
termination_by frames.length

private theorem scan_sizeOfEndPosition (input : ByteArray) (cap pos limit : Nat)
    (bound : limit ≤ input.size) (frames : List (Frame input.size)) (before after : Array Record)
    (result : scan input cap pos limit bound frames before = .ok after)
    (atEnd : pos = input.size) : after.size = before.size := by
  subst pos
  exact scan_sizeAtEnd input cap limit bound frames before after result

private theorem scan_nonlastOffsets (input : ByteArray) (cap pos limit : Nat)
    (bound : limit ≤ input.size) (frames : List (Frame input.size)) (before after : Array Record)
    (result : scan input cap pos limit bound frames before = .ok after)
    (initial : ∀ i < before.size, (recordAt before i).offset < input.size) :
    ∀ i, i + 1 < after.size → (recordAt after i).offset < input.size := by
  rw [scan.eq_def] at result
  by_cases active : pos < limit
  · simp only [dif_pos active] at result
    cases read : readHeader input pos limit active bound frames.isEmpty with
    | error reason => simp [read] at result
    | ok head =>
      simp only [read] at result
      split at result
      · contradiction
      let row : Record := ⟨head.kind, head.start, head.length, 1⟩
      by_cases strict : head.start < input.size
      · have pushStrict : ∀ i < (before.push row).size,
            (recordAt (before.push row) i).offset < input.size := by
          intro i inside
          by_cases last : i = before.size
          · subst i
            simpa [recordAt, Array.getElem?_push, row] using strict
          · have less : i < before.size := by simp only [Array.size_push] at inside; omega
            simpa [recordAt, Array.getElem?_push, last] using initial i less
        split at result
        · exact scan_nonlastOffsets input cap _ _ _ _ _ after result pushStrict
        · exact scan_nonlastOffsets input cap _ _ _ _ _ after result pushStrict
      · have atEnd : head.start = input.size := by have := head.inside; omega
        have length : head.length = 0 := by have := head.inside; omega
        have size : after.size = before.size + 1 := by
          split at result
          · have position : head.start + head.length = input.size := by omega
            simpa only [Array.size_push] using
              scan_sizeOfEndPosition input cap _ _ _ _ (before.push row) after result position
          · simpa only [Array.size_push] using
              scan_sizeOfEndPosition input cap _ _ _ _ (before.push row) after result atEnd
        intro i inside
        have earlier : i < before.size := by omega
        have fields : payloadFields (recordAt after i) = payloadFields (recordAt before i) := by
          have inPush : i < (before.push row).size := by simp; omega
          have eq : recordAt (before.push row) i = recordAt before i := by
            simp [recordAt, Array.getElem?_push, Nat.ne_of_lt earlier]
          split at result
          · exact (scan_retainsPayload input cap _ _ _ _ _ after result inPush).trans
              (congrArg payloadFields eq)
          · exact (scan_retainsPayload input cap _ _ _ _ _ after result inPush).trans
              (congrArg payloadFields eq)
        have offsets := congrArg (fun f : Kind × Nat × Nat => f.2.1) fields
        change (recordAt after i).offset = (recordAt before i).offset at offsets
        exact offsets.symm ▸ initial i earlier
  · simp only [dif_neg active] at result
    cases saved : frames with
    | nil =>
      simp only [saved] at result
      cases result
      exact fun i h => initial i (by omega)
    | cons frame rest =>
      let updated := before.modify frame.index fun r => { r with items := before.size - frame.index }
      apply scan_nonlastOffsets input cap pos frame.stop frame.bound rest updated after
        (by simpa only [saved] using result)
      intro i inside
      have less : i < before.size := by simpa [updated] using inside
      by_cases last : i = frame.index
      · subst i
        simpa [updated, recordAt, Array.getElem?_modify, Array.getElem?_eq_getElem less] using initial _ less
      · simpa [updated, recordAt, Array.getElem?_modify, Ne.symm last] using initial _ less
termination_by (input.size - pos, frames.length)
decreasing_by
  · have := head.progress
    have := head.inside
    exact Prod.Lex.left _ _ (by omega)
  · have := head.listProgress (by assumption)
    have := head.inside
    exact Prod.Lex.left _ _ (by omega)
  · rw [saved]
    exact Prod.Lex.right _ (by simp)

theorem decodedNonlastOffset {wire : ByteArray} {rows : Array Record}
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (i : Nat) (later : i + 1 < rows.size) : (recordAt rows i).offset < wire.size := by
  unfold Discv5.RLPDecode.reference rlp_decode at parsed
  split at parsed
  · contradiction
  · exact scan_nonlastOffsets wire _ _ _ _ [] #[] rows parsed (by simp) i later

theorem decodedFirstChildHeads {wire : ByteArray} {rows : Array Record}
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (rootList : (recordAt rows 0).kind = .list) (childPresent : 1 < rows.size) :
    ∃ (nonempty : 0 < wire.size) (root : Head 0 wire.size)
      (childBound : root.start < root.start + root.length)
      (child : Head root.start (root.start + root.length)),
      readHeader wire 0 wire.size nonempty (Nat.le_refl _) true = .ok root ∧
      readHeader wire root.start (root.start + root.length) childBound root.inside false = .ok child ∧
      payloadFields (recordAt rows 0) = (root.kind, root.start, root.length) ∧
      payloadFields (recordAt rows 1) = (child.kind, child.start, child.length) ∧
      (child.kind = .bytes → child.length = 64 → rows.size + 63 ≤ wire.size) := by
  unfold Discv5.RLPDecode.reference rlp_decode at parsed
  split at parsed
  · contradiction
  next notEmpty =>
    have active : 0 < wire.size := by omega
    rw [scan.eq_def] at parsed
    simp only [dif_pos active, List.isEmpty_nil] at parsed
    cases rootRead : readHeader wire 0 wire.size active (Nat.le_refl _) true with
    | error reason => simp [rootRead] at parsed
    | ok root =>
      simp only [rootRead] at parsed
      split at parsed
      · contradiction
      split at parsed
      next rootBytes =>
        have keep := scan_retainsPayload wire _ _ _ _ [] _ rows parsed (i := 0) (by simp)
        have kind := congrArg (fun f : Kind × Nat × Nat => f.1) keep
        simp [payloadFields, recordAt, rootBytes] at kind
        change (recordAt rows 0).kind = .bytes at kind
        rw [rootList] at kind
        contradiction
      next listRoot =>
        have keepRoot := scan_retainsPayload wire _ _ _ _ _ _ rows parsed (i := 0) (by simp)
        have fieldsRoot : payloadFields (recordAt rows 0) = (root.kind, root.start, root.length) := by
          simpa [payloadFields, recordAt] using keepRoot
        have ends := readHeader_root_end rootRead
        rw [scan.eq_def] at parsed
        by_cases someChild : root.start < root.start + root.length
        · simp only [dif_pos someChild, List.isEmpty_cons] at parsed
          cases childRead : readHeader wire root.start (root.start + root.length) someChild root.inside false with
          | error reason => simp [childRead] at parsed
          | ok child =>
            simp only [childRead] at parsed
            split at parsed
            · contradiction
            have childFields : payloadFields (recordAt rows 1) = (child.kind, child.start, child.length) := by
              split at parsed
              · have hit := scan_retainsPayload wire _ _ _ _ _ _ rows parsed (i := 1) (by simp)
                simpa [payloadFields, recordAt] using hit
              · have hit := scan_retainsPayload wire _ _ _ _ _ _ rows parsed (i := 1) (by simp)
                simpa [payloadFields, recordAt] using hit
            refine ⟨active, root, someChild, child, rootRead, childRead, fieldsRoot, childFields, ?_⟩
            intro bytes count
            split at parsed
            · have begins := root.listProgress listRoot
              have childProgress := child.progress
              have inside := child.inside
              have start : root.start ≤ child.start := by
                -- For a byte string, parsing starts at the payload or at its own first byte.
                exact readHeader_start_ge childRead
              exact scan_sizeProgress wire _ _ _ _ _ _ rows parsed
                (by simp only [Array.size_push, Array.size_empty]; omega) (by omega)
            next childList =>
              rw [bytes] at childList
              contradiction
        · simp only [dif_neg someChild] at parsed
          have noMore : ¬root.start < wire.size := by omega
          rw [scan.eq_def] at parsed
          simp only [dif_neg noMore, Except.ok.injEq] at parsed
          rw [← parsed] at childPresent
          simp at childPresent

theorem decodedRowsBound {wire : ByteArray} {rows : Array Record}
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (rootList : (recordAt rows 0).kind = .list) (childPresent : 1 < rows.size)
    (signatureKind : (recordAt rows 1).kind = .bytes)
    (signatureWidth : (recordAt rows 1).length = 64) :
    rows.size + 63 ≤ wire.size := by
  obtain ⟨_, _, _, child, _, _, _, fields, bound⟩ :=
    decodedFirstChildHeads parsed rootList childPresent
  have kind := congrArg (fun fields : Kind × Nat × Nat => fields.1) fields
  have width := congrArg (fun fields : Kind × Nat × Nat => fields.2.2) fields
  exact bound (kind.symm.trans signatureKind) (width.symm.trans signatureWidth)

end Discv5.ENRDecode
