import ImportedProofs.Discv5ENRDecode.CanonicalHead
import ImportedProofs.Discv5RLPDecode.Reference

namespace Discv5.ENRDecode

open Rlp.Reference
open EthLib.Serialization.Rlp

set_option maxRecDepth 12000
set_option maxHeartbeats 7000000

structure RowInterval where
  row : Nat
  first : Nat
  stop : Nat

/-- Completed sibling rows with their original wire intervals. The interval
list is reversed so that closing an item extends the witness by one row. -/
inductive WireForest (wire : ByteArray) (rows : Array Record) :
    Nat → Nat → Nat → Nat → List RowInterval → Prop
  | empty (index cursor : Nat) : WireForest wire rows index index cursor cursor []
  | bytes {first i origin cursor off len extents} :
    WireForest wire rows first i origin cursor extents →
    rows[i]? = some ⟨.bytes, off, len, 1⟩ →
    cursor < off + len → off + len ≤ wire.size →
    encode (.bytes (wire.extract off (off + len))) = .ok (wire.extract cursor (off + len)) →
    WireForest wire rows first (i + 1) origin (off + len) (⟨i, cursor, off + len⟩ :: extents)
  | list {first i finish origin cursor off len extents inner} :
    WireForest wire rows first i origin cursor extents →
    rows[i]? = some ⟨.list, off, len, finish - i⟩ →
    cursor < off → off + len ≤ wire.size →
    lengthPrefix .list len = .ok (wire.extract cursor off) →
    WireForest wire rows (i + 1) finish off (off + len) inner →
    WireForest wire rows first finish origin (off + len) (⟨i, cursor, off + len⟩ :: extents)

theorem WireForest.indexOrder {wire rows first finish origin stop extents}
    (forest : WireForest wire rows first finish origin stop extents) : first ≤ finish := by
  induction forest <;> omega

theorem WireForest.positionOrder {wire rows first finish origin stop extents}
    (forest : WireForest wire rows first finish origin stop extents) : origin ≤ stop := by
  induction forest <;> omega

theorem WireForest.transport {wire rows table first finish origin stop extents}
    (forest : WireForest wire rows first finish origin stop extents)
    (same : ∀ i, first ≤ i → i < finish → table[i]? = rows[i]?) :
    WireForest wire table first finish origin stop extents := by
  induction forest with
  | empty => exact .empty _ _
  | bytes earlier row progress fit canon ih =>
    have h := earlier.indexOrder
    exact .bytes (ih fun i lo hi => same i lo (by omega))
      ((same _ (by omega) (by omega)).trans row) progress fit canon
  | list earlier row progress fit canon child ihPrior ihChild =>
    have h := earlier.indexOrder
    have hChild := child.indexOrder
    exact .list (ihPrior fun i lo hi => same i lo (by omega))
      ((same _ (by omega) (by omega)).trans row) progress fit canon
      (ihChild fun i lo hi => same i (by omega) hi)

inductive AdjacentIntervals : Nat → Nat → List RowInterval → Prop
  | empty (pos : Nat) : AdjacentIntervals pos pos []
  | next {start endAt rest} (e : RowInterval) :
      e.first = start → start < e.stop →
      AdjacentIntervals e.stop endAt rest → AdjacentIntervals start endAt (e :: rest)

private theorem AdjacentIntervals.snoc {start cursor rest}
    (earlier : AdjacentIntervals start cursor rest) {e : RowInterval}
    (starts : e.first = cursor) (progress : cursor < e.stop) :
    AdjacentIntervals start e.stop (rest ++ [e]) := by
  induction earlier with
  | empty pos => exact .next e starts progress (.empty _)
  | next first atStart larger other ih => exact .next first atStart larger (ih starts progress)

theorem WireForest.intervalOrder {wire rows first finish origin stop extents}
    (forest : WireForest wire rows first finish origin stop extents) :
    AdjacentIntervals origin stop extents.reverse := by
  induction forest with
  | empty => exact .empty _
  | @bytes first i origin cursor off len extents earlier row progress fit canon ih =>
    rw [List.reverse_cons]
    exact ih.snoc (e := ⟨i, cursor, off + len⟩) rfl progress
  | @list first i finish origin cursor off len extents inner earlier row progress fit canon child ihPrior ihChild =>
    rw [List.reverse_cons]
    exact ihPrior.snoc (e := ⟨i, cursor, off + len⟩) rfl (by dsimp; omega)

/-- Wire boundaries and row payload sizes for a completed sibling. -/
def RowInterval.Decodes (wire : ByteArray) (rows : Array Record) (e : RowInterval) : Prop :=
  let r := recordAt rows e.row
  e.row < rows.size ∧ r.offset + r.length = e.stop ∧
    encode (itemAt rows wire e.row) = .ok (wire.extract e.first e.stop) ∧
    match r.kind with
    | .bytes => itemAt rows wire e.row = .bytes (wire.extract r.offset e.stop)
    | .list => e.first < r.offset ∧ lengthPrefix .list r.length = .ok (wire.extract e.first r.offset)

private theorem extendChildIndices {rows : Array Record} {first i : Nat}
    (parts : Partition rows first i) (positive : 0 < (recordAt rows i).items) :
    childIndices rows first (i + (recordAt rows i).items) = childIndices rows first i ++ [i] := by
  induction parts with
  | done i =>
    rw [childIndices, if_pos (by omega), Nat.max_eq_right positive, childIndices,
      if_neg (Nat.lt_irrefl _), childIndices, if_neg (Nat.lt_irrefl _)]
    rfl
  | @next first i inside pos rest ih =>
    have bound := rest.ordered
    rw [childIndices, if_pos (by omega), Nat.max_eq_right pos]
    rw [show childIndices rows first i = first :: childIndices rows (first + (recordAt rows first).items) i by
      rw [childIndices, if_pos (by omega), Nat.max_eq_right pos]]
    simp [ih positive]

private theorem recordAtFound {rows : Array Record} {i : Nat} {r : Record}
    (row : rows[i]? = some r) : i < rows.size ∧ recordAt rows i = r := by
  refine ⟨?_, by simp [recordAt, row]⟩
  by_cases inside : i < rows.size
  · exact inside
  · simp [Array.getElem?_eq_none (by omega : rows.size ≤ i)] at row

theorem WireForest.decoded {wire rows first finish origin stop extents}
    (forest : WireForest wire rows first finish origin stop extents) :
    ∃ items, DecodedForest wire rows first finish items ∧
      extents.reverse.map RowInterval.row = childIndices rows first finish ∧
      (∀ e ∈ extents, e.Decodes wire rows) ∧
      joinEncodings items.reverse = .ok (wire.extract origin stop) := by
  induction forest with
  | empty i pos =>
    refine ⟨[], .empty i, ?_, by simp, ?_⟩
    · rw [childIndices, if_neg (Nat.lt_irrefl _)]
      rfl
    · simp [joinEncodings]
  | @bytes first i origin cursor off len extents earlier row progress fit canon ih =>
    obtain ⟨items, decoded, indices, individually, joined⟩ := ih
    obtain ⟨inside, found⟩ := recordAtFound row
    have value : itemAt rows wire i = .bytes (wire.extract off (off+len)) := by
      rw [itemAt, dif_pos inside]
      simp [found]
    have extension := extendChildIndices decoded.partition (by simp [found])
    simp only [found] at extension
    have singleton := joinEncodings_cons_bytes canon (show joinEncodings [] = .ok .empty by rfl)
    rw [ByteArray.append_empty] at singleton
    refine ⟨_, .bytes decoded row fit, ?_, ?_, ?_⟩
    · rw [List.reverse_cons, List.map_append, indices, extension]
      rfl
    · intro e one
      rcases List.mem_cons.mp one with rfl | old
      · simp [RowInterval.Decodes, found, value, canon, inside]
      · exact individually e old
    · rw [List.reverse_cons, joinEncodings_append joined singleton,
        wireIntervals_append earlier.positionOrder (Nat.le_of_lt progress) fit]
  | @list first i finish origin cursor off len extents inner earlier row progress fit canon child ihPrior ihChild =>
    obtain ⟨items, decoded, indices, individually, joined⟩ := ihPrior
    obtain ⟨contents, decodedChild, _, _, body⟩ := ihChild
    obtain ⟨inside, found⟩ := recordAtFound row
    have ordered := child.indexOrder
    have ends : i + (finish - i) = finish := by omega
    have value : itemAt rows wire i = .list contents.reverse := by
      rw [itemAt, dif_pos inside]
      simp [found, childrenOf, ends, ← decodedChild.values]
    have extension := extendChildIndices decoded.partition (by simp [found]; omega)
    simp only [found, ends] at extension
    have encoded : encode (.list contents.reverse) = .ok (wire.extract cursor (off + len)) := by
      rw [encode, body]
      simp only [bind, Except.bind, ByteArray.size_extract, Nat.min_eq_left fit,
        Nat.add_sub_cancel_left, canon, pure, Except.pure,
        wireIntervals_append (Nat.le_of_lt progress) (Nat.le_add_right _ _) fit]
    have singleton := joinEncodings_cons_bytes encoded (show joinEncodings [] = .ok .empty by rfl)
    rw [ByteArray.append_empty] at singleton
    refine ⟨_, .list decoded row fit decodedChild, ?_, ?_, ?_⟩
    · rw [List.reverse_cons, List.map_append, indices, extension]
      rfl
    · intro e one
      rcases List.mem_cons.mp one with rfl | old
      · simp [RowInterval.Decodes, found, value, encoded, progress, canon, inside]
      · exact individually e old
    · rw [List.reverse_cons, joinEncodings_append joined singleton,
        wireIntervals_append earlier.positionOrder (by omega) fit]

private inductive WireParents (wire : ByteArray) (rows : Array Record) :
    List (Frame wire.size) → Nat → Nat → Nat → Prop
  | root {start len} :
    rows[0]? = some ⟨.list, start, len, 1⟩ →
    start + len = wire.size →
    lengthPrefix .list len = .ok (wire.extract 0 start) →
    WireParents wire rows [⟨0, wire.size, Nat.le_refl _⟩] 1 start (start + len)
  | nested {stack first i origin cursor limit bound off len extents} :
    WireParents wire rows stack first origin limit →
    WireForest wire rows first i origin cursor extents →
    rows[i]? = some ⟨.list, off, len, 1⟩ →
    cursor < off → off + len ≤ limit →
    lengthPrefix .list len = .ok (wire.extract cursor off) →
    WireParents wire rows (⟨i, limit, bound⟩ :: stack) (i + 1) off (off + len)

private theorem WireParents.transport {wire rows table stack first origin limit}
    (parents : WireParents wire rows stack first origin limit)
    (same : ∀ i, i < first → table[i]? = rows[i]?) : WireParents wire table stack first origin limit := by
  induction parents with
  | root row extent prefixEncoded =>
    exact .root ((same 0 (by decide)).trans row) extent prefixEncoded
  | nested parents prior row progress fit canonical ih =>
    have ordered := prior.indexOrder
    exact .nested (ih fun i less => same i (by omega))
      (prior.transport fun i _ less => same i (by omega))
      ((same _ (by omega)).trans row) progress fit canonical

private theorem scan_wireForest {wire : ByteArray} (canon : CanonicalHeads wire)
    (cap pos limit : Nat) (bound : limit ≤ wire.size) (stack : List (Frame wire.size))
    (rows final : Array Record) (first origin : Nat) (extents : List RowInterval)
    (parents : WireParents wire rows stack first origin limit)
    (prior : WireForest wire rows first rows.size origin pos extents)
    (atLimit : pos ≤ limit) (done : scan wire cap pos limit bound stack rows = .ok final) :
    ∃ start len children, (recordAt final 0).kind = .list ∧ (recordAt final 0).offset = start ∧
      (recordAt final 0).length = len ∧ start + len = wire.size ∧
      lengthPrefix .list len = .ok (wire.extract 0 start) ∧ WireForest wire final 1 final.size start wire.size children := by
  rw [scan.eq_def] at done
  by_cases here : pos < limit
  · rw [dif_pos here] at done
    cases parsed : readHeader wire pos limit here bound stack.isEmpty with
    | error e => simp only [parsed] at done; contradiction
    | ok head =>
      simp only [parsed] at done
      split at done <;> try contradiction
      have header := canon (readHeader_sound parsed)
      obtain ⟨kind, start, len, progress, fit, listProgress⟩ := head
      let row : Record := ⟨kind, start, len, 1⟩
      have parentFirst := prior.indexOrder
      have pushed := parents.transport (table := rows.push row) (fun i less => by
        simp [Array.getElem?_push, Nat.ne_of_lt (show i < rows.size by omega)])
      have copied := prior.transport (table := rows.push row) (fun i _ less => by
        simp [Array.getElem?_push, Nat.ne_of_lt less])
      have last : (rows.push row)[rows.size]? = some row := by simp
      cases kind with
      | bytes =>
        simp only [Head.upstream] at header
        exact scan_wireForest canon cap (start + len) limit bound stack (rows.push row) final first origin _
          pushed (by simpa using WireForest.bytes copied last progress (Nat.le_trans fit bound) header) fit done
      | list =>
        simp only [Head.upstream, Nat.add_sub_cancel_left] at header
        let frame : Frame wire.size := ⟨rows.size, limit, bound⟩
        exact scan_wireForest canon cap start (start + len) (Nat.le_trans fit bound) (frame :: stack)
          (rows.push row) final (rows.size + 1) start _
          (WireParents.nested pushed copied last (listProgress rfl) fit header)
          (by simpa using WireForest.empty (wire := wire) (rows := rows.push row) (rows.size + 1) start)
          (by omega) done
  · rw [dif_neg here] at done
    have reached : pos = limit := by omega
    cases parents with
    | @root off len row total canonical =>
      let closed := rows.modify 0 fun r => { r with items := rows.size }
      change scan wire cap pos wire.size _ [] closed = .ok final at done
      rw [scan.eq_def, dif_neg (by omega)] at done
      have sameFinal := Except.ok.inj done
      subst final
      have copied := prior.transport (table := closed) (fun i lo _ => by
        simp [closed, Array.getElem?_modify, Nat.ne_of_lt (show 0 < i by omega)])
      have atRoot : recordAt closed 0 = ⟨.list, origin, len, rows.size⟩ := by
        simp [closed, recordAt, Array.getElem?_modify, row]
      refine ⟨origin, len, extents, ?_, ?_, ?_, total, canonical, ?_⟩
      all_goals try simp [atRoot]
      simpa only [reached, total, closed, Array.size_modify] using copied
    | @nested outer outerFirst i outerOrigin cursor parentLimit parentBound origin len earlier parent nested row progress fit canonical =>
      let updated := rows.modify i fun r => { r with items := rows.size - i }
      have same (j : Nat) (different : i ≠ j) : updated[j]? = rows[j]? := by
        simp [updated, Array.getElem?_modify, different]
      have before := parent.transport (table := updated) (fun j less => same j (by
        have := nested.indexOrder
        omega))
      have preserved := nested.transport (table := updated) (fun j _ less => same j (by omega))
      have inner := prior.transport (table := updated) (fun j lo _ => same j (by omega))
      have found : updated[i]? = some ⟨.list, origin, len, rows.size - i⟩ := by
        simp [updated, Array.getElem?_modify, row]
      have innerAt : WireForest wire updated (i + 1) rows.size origin (origin + len) extents := by
        rw [← reached]
        exact inner
      have extent : WireForest wire updated outerFirst updated.size outerOrigin pos
          (⟨i, cursor, origin + len⟩ :: earlier) := by
        rw [reached]
        exact (by simpa only [updated, Array.size_modify] using
          WireForest.list preserved found progress (Nat.le_trans fit parentBound) canonical innerAt)
      exact scan_wireForest canon cap pos parentLimit parentBound outer updated final outerFirst
        outerOrigin _ before extent (by omega) done
termination_by (wire.size - pos, stack.length)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.left _ _ (by have := listProgress rfl; omega)
  · exact Prod.Lex.right _ (by simp_all)

theorem decoded_wireForest {wire : ByteArray} {rows : Array Record} (bounded : wire.size ≤ 300)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (list : (recordAt rows 0).kind = .list) :
    ∃ children, (recordAt rows 0).offset + (recordAt rows 0).length = wire.size ∧
      lengthPrefix .list (recordAt rows 0).length = .ok (wire.extract 0 (recordAt rows 0).offset) ∧
      WireForest wire rows 1 rows.size (recordAt rows 0).offset wire.size children := by
  let canon : CanonicalHeads wire := canonicalHeadsOfEnr bounded
  unfold Discv5.RLPDecode.reference rlp_decode at parsed
  split at parsed <;> try contradiction
  next nonempty =>
    have here : 0 < wire.size := by omega
    rw [scan.eq_def, dif_pos here] at parsed
    cases headRead : readHeader wire 0 wire.size here (Nat.le_refl _) true with
    | error e => simp [headRead] at parsed
    | ok head =>
      simp only [List.isEmpty_nil, headRead] at parsed
      split at parsed <;> try contradiction
      have canonical := canon (readHeader_sound headRead)
      have finished := readHeader_root_end headRead
      obtain ⟨kind, off, len, progress, inside, listProgress⟩ := head
      cases kind with
      | bytes =>
        change off + len = wire.size at finished
        change scan wire _ (off + len) wire.size _ [] #[⟨.bytes, off, len, 1⟩] = .ok rows at parsed
        rw [scan.eq_def, dif_neg (by omega)] at parsed
        cases parsed
        simp [recordAt] at list
      | list =>
        simp only [Head.upstream, Nat.add_sub_cancel_left] at canonical
        let row : Record := ⟨.list, off, len, 1⟩
        have parent : WireParents wire #[row] [⟨0, wire.size, Nat.le_refl _⟩] 1 off (off + len) :=
          .root rfl finished canonical
        obtain ⟨start, size, children, _, atStart, atLength, extent, prefixEncoded, forest⟩ :=
          scan_wireForest canon _ off (off + len) inside _ _ _ 1 off [] parent (.empty 1 off) (by omega) parsed
        exact ⟨children, by rw [atStart, atLength]; exact extent,
          by rw [atStart, atLength]; exact prefixEncoded, atStart.symm ▸ forest⟩

end Discv5.ENRDecode
