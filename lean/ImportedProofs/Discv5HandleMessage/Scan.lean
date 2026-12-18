import ImportedProofs.Discv5HandleMessage.Forest

namespace Discv5.HandleMessage
open Rlp.Reference EthLib.Serialization.Rlp
open ENRDecode (CanonicalHeads canonicalHeadsOfMessage)

set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

inductive Parents (wire : ByteArray) (rs : Array Record) :
    List (Frame wire.size) → Nat → Nat → Nat → Prop where
  | root : Parents wire rs [] 0 0 wire.size
  | more {stack first start cursor off len i items limit bound}
      (prior : Parents wire rs stack first start limit)
      (siblings : Forest wire rs first i start cursor items)
      (record : rs[i]? = some ⟨.list,off,len,1⟩)
      (progress : cursor ≤ off) (nested : off + len ≤ limit)
      (header : lengthPrefix .list len = .ok (wire.extract cursor off)) :
      Parents wire rs (⟨i,limit,bound⟩::stack) (i+1) off (off+len)

variable {wire : ByteArray} {rs : Array Record} {stack : List (Frame wire.size)}
  {first start limit : Nat}

theorem Parents.transport {table : Array Record} (p : Parents wire rs stack first start limit)
    (same : ∀ j, j < first → table[j]? = rs[j]?) :
    Parents wire table stack first start limit := by
  induction p with
  | root => exact .root
  | more prior siblings record progress nested header ih =>
    have := siblings.decoded.ordered
    exact .more (ih fun _ hi => same _ (by omega))
      (siblings.transport fun _ _ hi => same _ (by omega))
      ((same _ (by omega)).trans record) progress nested header

private def finishRow (rs : Array Record) (i : Nat) :=
  rs.modify i fun r => {r with items := rs.size-i}

private theorem finishRow_away {i j : Nat} (ne : i ≠ j) (rs : Array Record) :
    (finishRow rs i)[j]? = rs[j]? := by simp [finishRow,Array.getElem?_modify,ne]

private theorem finishRow_at {i off len : Nat} (r : rs[i]? = some ⟨.list,off,len,1⟩) :
    (finishRow rs i)[i]? = some ⟨.list,off,len,rs.size-i⟩ := by
  simp [finishRow,Array.getElem?_modify,r]

private theorem close_less {a b c d : Nat} (same : a = b) (lt : c < d) :
    Prod.Lex (fun x y : Nat => x < y) (fun x y : Nat => x < y) (a,c) (b,d) := by
  subst b
  exact Prod.Lex.right _ lt

theorem scan_geometry (wire : ByteArray) (canonical : CanonicalHeads wire)
    (cap pos limit : Nat) (bound : limit ≤ wire.size) (here : pos ≤ limit)
    (stack : List (Frame wire.size)) (rs result : Array Record) (first start : Nat) (items : List Item)
    (parents : Parents wire rs stack first start limit)
    (forest : Forest wire rs first rs.size start pos items)
    (ok : scan wire cap pos limit bound stack rs = .ok result) :
    ∀ j < result.size, Geometry wire result j := by
  rw [scan.eq_def] at ok
  by_cases more : pos < limit
  · rw [dif_pos more] at ok
    cases parsed : readHeader wire pos limit more bound stack.isEmpty with
    | error => simp [parsed] at ok
    | ok head =>
      have check := canonical (readHeader_sound parsed)
      obtain ⟨kind,off,len,progress,fits,advance⟩ := head
      rw [parsed] at ok
      simp only at ok
      split at ok
      · contradiction
      let next : Record := ⟨kind,off,len,1⟩
      have kept (j : Nat) (h : j < rs.size) : (rs.push next)[j]? = rs[j]? := by
        simp [Array.getElem?_push,Nat.ne_of_lt h]
      have p := parents.transport (table := rs.push next)
        (fun j hi => kept j (Nat.lt_of_lt_of_le hi forest.decoded.ordered))
      have f := forest.transport (table := rs.push next) (fun j _ hi => kept j hi)
      have cell : (rs.push next)[rs.size]? = some next := by simp
      cases kind with
      | bytes =>
        simp [Head.upstream] at check
        exact scan_geometry wire canonical cap (off+len) limit bound fits stack (rs.push next)
          result first start _ p
          (by simpa using f.bytes cell (Nat.le_of_lt progress) (Nat.le_trans fits bound) check) ok
      | list =>
        simp [Head.upstream] at check
        exact scan_geometry wire canonical cap off (off+len) (Nat.le_trans fits bound) (by omega)
          (⟨rs.size,limit,bound⟩::stack) (rs.push next) result (rs.size+1) off []
          (.more p f cell (Nat.le_of_lt (advance rfl)) fits check)
          (by rw [Array.size_push]; exact .empty _ _ (by omega)) ok
  · rw [dif_neg more] at ok
    have ended : pos = limit := by omega
    subst pos
    generalize eq : stack = saved at parents
    cases parents with
    | root =>
      rw [eq] at ok
      cases ok
      exact fun j hj => forest.geometry j (Nat.zero_le _) hj
    | @more outer first start cursor off len i siblings limit bound prior before record progress nested header =>
      rw [eq] at ok
      have earlier := before.decoded.ordered
      have p := prior.transport (table := finishRow rs i) (fun j hj => finishRow_away (by omega) rs)
      have f := before.transport (table := finishRow rs i) (fun j _ hj => finishRow_away (by omega) rs)
      have done := forest.transport (table := finishRow rs i) (fun j hj _ => finishRow_away (by omega) rs)
      have whole := f.list (finishRow_at record) progress bound header done
      exact scan_geometry wire canonical cap _ limit (by assumption) nested outer (finishRow rs i)
        result first start _ p (by simpa [finishRow] using whole) ok
termination_by (wire.size-pos,stack.length)
decreasing_by
  all_goals first
    | apply close_less <;> first | omega | simp [eq]
    | apply Prod.Lex.left; have := advance rfl; omega
    | apply Prod.Lex.left; omega

theorem message_geometry (bound : wire.size ≤ 1279)
    (decoded : RLPDecode.reference .message wire = .ok rs) :
    ∀ j < rs.size, Geometry wire rs j := by
  unfold RLPDecode.reference rlp_decode at decoded
  split at decoded
  · contradiction
  · exact scan_geometry wire (fun proof => canonicalHeadsOfMessage bound proof) _ 0 wire.size
      (Nat.le_refl _) (Nat.zero_le _) [] #[] rs 0 0 [] .root (.empty 0 0 (Nat.zero_le _)) decoded

end Discv5.HandleMessage
