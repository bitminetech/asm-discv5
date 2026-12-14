import ImportedProofs.Discv5ENRDecode.ContentEncoding

namespace Discv5.ENRDecode

open EthLib.Serialization.Rlp

theorem joinEncodings_append {left right : List Item} {a b : ByteArray}
    (encodedLeft : joinEncodings left = .ok a) (encodedRight : joinEncodings right = .ok b) :
    joinEncodings (left ++ right) = .ok (a ++ b) := by
  induction left generalizing a with
  | nil =>
    rw [joinEncodings] at encodedLeft
    cases encodedLeft
    simpa only [List.nil_append, ByteArray.empty_append] using encodedRight
  | cons item tail ih =>
    cases first : encode item with
    | error error => simp [joinEncodings, first, bind, Except.bind] at encodedLeft
    | ok x =>
      have encTail : ∃ bytes, joinEncodings tail = .ok bytes := by
        cases enc : joinEncodings tail with
        | ok bytes => exact ⟨bytes, rfl⟩
        | error error =>
          have impossible : joinEncodings (item :: tail) = .error error := by
            simp only [joinEncodings, first, bind, Except.bind]
            rw [joinFrom_start, enc]
            rfl
          rw [encodedLeft] at impossible
          contradiction
      obtain ⟨y, tailEncoded⟩ := encTail
      have same : a = x ++ y :=
        Except.ok.inj (encodedLeft.symm.trans (joinEncodings_cons_bytes first tailEncoded))
      rw [List.cons_append, joinEncodings_cons_bytes first (ih tailEncoded), same, ByteArray.append_assoc]

theorem wireIntervals_append {wire : ByteArray} {lo mid hi : Nat}
    (left : lo ≤ mid) (right : mid ≤ hi) (bound : hi ≤ wire.size) :
    wire.extract lo mid ++ wire.extract mid hi = wire.extract lo hi := by
  apply ByteArray.ext
  apply Array.ext
  · change (wire.extract lo mid ++ wire.extract mid hi).size = (wire.extract lo hi).size
    simp only [ByteArray.size_append, ByteArray.size_extract,
      Nat.min_eq_left (Nat.le_trans right bound), Nat.min_eq_left bound]
    omega
  · intro i hleft hright
    change (wire.extract lo mid ++ wire.extract mid hi)[i] = (wire.extract lo hi)[i]
    rw [ByteArray.getElem_extract hright]
    by_cases before : i < (wire.extract lo mid).size
    · rw [ByteArray.getElem_append_left before, ByteArray.getElem_extract before]
    · have after : (wire.extract lo mid).size ≤ i := Nat.le_of_not_gt before
      rw [ByteArray.getElem_append_right after, ByteArray.getElem_extract]
      congr 1
      rw [ByteArray.size_extract, Nat.min_eq_left (Nat.le_trans right bound)] at *
      omega

def CanonicalHeads (wire : ByteArray) : Prop :=
  ∀ {pos stop : Nat} {bound : stop ≤ wire.size} {head : ItemHead pos stop},
    readHead wire pos stop bound = .ok head →
    match head with
    | .bytes value next _ _ => encode (.bytes value) = .ok (wire.extract pos next)
    | .list start next _ _ _ => lengthPrefix .list (next - start) = .ok (wire.extract pos start)

private def EncodedThrough (wire : ByteArray) (start cursor : Nat) (list : OpenList wire.size) : Prop :=
  start ≤ cursor ∧ cursor ≤ list.stop ∧ joinEncodings list.done.reverse = .ok (wire.extract start cursor)

private inductive CanonicalContext (wire : ByteArray) (origin endAt : Nat) :
    Nat → Nat → List (OpenList wire.size) → Prop
  | root : CanonicalContext wire origin endAt origin endAt []
  | nested {outerStart cursor innerStart innerLimit : Nat} {parent : OpenList wire.size}
      {outer : List (OpenList wire.size)} :
      EncodedThrough wire outerStart cursor parent →
      cursor ≤ innerStart → innerStart ≤ innerLimit → innerLimit ≤ parent.stop →
      lengthPrefix .list (innerLimit - innerStart) = .ok (wire.extract cursor innerStart) →
      CanonicalContext wire origin endAt outerStart parent.stop outer →
      CanonicalContext wire origin endAt innerStart innerLimit (parent :: outer)

private theorem emptyInterval (wire : ByteArray) (p : Nat) (fit : p ≤ wire.size) :
    wire.extract p p = ByteArray.empty := by
  apply ByteArray.ext
  apply Array.ext
  · change (wire.extract p p).size = 0
    rw [ByteArray.size_extract, Nat.min_eq_left fit, Nat.sub_self]
  · intro i hi _
    change i < (wire.extract p p).size at hi
    rw [ByteArray.size_extract, Nat.min_eq_left fit, Nat.sub_self] at hi
    omega

private theorem extendEncoded {wire : ByteArray} {start cursor next : Nat}
    {current : OpenList wire.size} {item : Item}
    (prefixDone : EncodedThrough wire start cursor current)
    (progress : cursor ≤ next) (fit : next ≤ current.stop)
    (one : encode item = .ok (wire.extract cursor next)) :
    EncodedThrough wire start next {current with done := item :: current.done} := by
  obtain ⟨before, _, encoded⟩ := prefixDone
  refine ⟨Nat.le_trans before progress, fit, ?_⟩
  have singleton := joinEncodings_cons_bytes one (show joinEncodings [] = .ok .empty from rfl)
  rw [ByteArray.append_empty] at singleton
  change joinEncodings (List.reverse (item :: current.done)) = _
  rw [List.reverse_cons, joinEncodings_append encoded singleton,
    wireIntervals_append before progress (Nat.le_trans fit current.bounded)]

private theorem canonicalDecoderLoop {wire : ByteArray} (canon : CanonicalHeads wire)
    (pos : Nat) (current : OpenList wire.size) (outer : List (OpenList wire.size))
    (items : List Item) (origin endAt start : Nat)
    (active : EncodedThrough wire start pos current)
    (ctx : CanonicalContext wire origin endAt start current.stop outer)
    (decoded : decodeItemsLoop wire pos current outer = .ok items) :
    joinEncodings items = .ok (wire.extract origin endAt) := by
  rw [decodeItemsLoop.eq_def] at decoded
  by_cases more : pos < current.stop
  · simp only [dif_pos more] at decoded
    cases headRead : readHead wire pos current.stop current.bounded with
    | error error => simp [headRead] at decoded
    | ok head =>
      have canonical := canon headRead
      cases head with
      | bytes value next progress fit =>
        simp only [headRead] at decoded
        have advance := extendEncoded active (Nat.le_of_lt progress) fit canonical
        exact canonicalDecoderLoop canon next _ outer items origin endAt start advance ctx decoded
      | list innerStart next progress inside fit =>
        simp only [headRead] at decoded
        have nested := CanonicalContext.nested active (Nat.le_of_lt progress) inside fit canonical ctx
        have innerFit := Nat.le_trans inside (Nat.le_trans fit current.bounded)
        have begin : EncodedThrough wire innerStart innerStart
            ⟨next, Nat.le_trans fit current.bounded, []⟩ :=
          ⟨Nat.le_refl _, inside, by rw [emptyInterval wire innerStart innerFit]; rfl⟩
        exact canonicalDecoderLoop canon innerStart _ (current :: outer) items origin endAt innerStart
          begin nested decoded
  · have ends : pos = current.stop := Nat.le_antisymm active.2.1 (Nat.le_of_not_gt more)
    simp only [dif_neg more] at decoded
    cases ctx with
    | root =>
      simp only [Except.ok.injEq] at decoded
      rw [← decoded, ← ends]
      exact active.2.2
    | @nested outerStart cursor _ _ parent rest prefixDone headerProgress payloadFit
        parentFit prefixEquality parentContext =>
      have encoded : encode (.list current.done.reverse) = .ok (wire.extract cursor pos) := by
        have size : (wire.extract start pos).size = pos - start := by
          rw [ByteArray.size_extract, Nat.min_eq_left (ends ▸ current.bounded)]
        simp only [encode, bind, Except.bind, active.2.2]
        rw [size, ends, prefixEquality]
        rw [← ends]
        exact congrArg Except.ok
          (wireIntervals_append headerProgress (ends.symm ▸ payloadFit) (ends.symm ▸ current.bounded))
      have progress : cursor ≤ pos := Nat.le_trans headerProgress active.1
      have fit : pos ≤ parent.stop := ends.symm ▸ parentFit
      have advance := extendEncoded prefixDone progress fit encoded
      exact canonicalDecoderLoop canon pos _ rest items origin endAt outerStart advance parentContext decoded
termination_by (wire.size - pos, outer.length)
decreasing_by
  · exact Prod.Lex.left _ _ (by have := current.bounded; omega)
  · exact Prod.Lex.left _ _ (by have := current.bounded; omega)
  · apply Prod.Lex.right
    rw [show outer = parent :: rest by assumption]
    exact Nat.lt_succ_self _

theorem canonicalListPayload {wire : ByteArray} (canon : CanonicalHeads wire)
    {start stop : Nat} {fit : stop ≤ wire.size} (ordered : start ≤ stop) {items : List Item}
    (decoded : decodeItems wire start stop fit = .ok items) :
    joinEncodings items = .ok (wire.extract start stop) := by
  exact canonicalDecoderLoop canon start ⟨stop, fit, []⟩ [] items start stop start
    ⟨Nat.le_refl _, ordered,
      by rw [emptyInterval wire start (Nat.le_trans ordered fit)]; rfl⟩ .root decoded

end Discv5.ENRDecode
