import ImportedProofs.Discv5ENRDecode.X86Scan

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Rlp.Reference
open Portable (wireRowBytes)
open EthLib.Networking.Enr (Enr KEY_ID KEY_IP KEY_UDP KEY_IP6 KEY_UDP6 keyLt checkKeys flatten)
open EthLib.Serialization.Rlp (Item)

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

open scoped Classical

def requiredPairMask (key : ByteArray) (item : EthLib.Serialization.Rlp.Item) : BitVec 64 :=
  match item with
  | .list _ => 0
  | .bytes value =>
    if key = KEY_ID ∧ value = schemeV4 then 1
    else if key = keySecp256k1 ∧ value.size = 33 then 2 else 0

def publishPairKey (before : List UInt8) (key : ByteArray) (item : Item) : List UInt8 :=
  match item with
  | .list _ => before
  | .bytes value =>
    if key = keySecp256k1 ∧ value.size = 33 then value.data.toList else before

def recordRequiredMask (pairs : List (ByteArray × Item)) : BitVec 64 :=
  pairs.foldr (fun p mask => requiredPairMask p.1 p.2 ||| mask) 0

def recordPublishedKey (initial : List UInt8) (pairs : List (ByteArray × Item)) : List UInt8 :=
  pairs.foldl (fun before p => publishPairKey before p.1 p.2) initial
theorem checkKeys_pairwise {pairs : List (ByteArray × Item)}
    (checked : checkKeys pairs = .ok ()) :
    pairs.Pairwise (fun a b => keyLt a.1 b.1) := by
  induction pairs with
  | nil => exact .nil
  | cons a rest ih =>
    cases rest with
    | nil => exact .cons (by simp) .nil
    | cons b tail =>
      rw [checkKeys] at checked
      split at checked
      next order =>
        have later := ih checked
        have above := List.pairwise_cons.mp later
        refine .cons ?_ later
        intro p member
        rcases List.mem_cons.mp member with rfl | inside
        · exact order
        · exact List.lt_trans order (above.1 p inside)
      next unordered =>
        split at checked <;> contradiction

theorem pairLookup {pairs : List (ByteArray × Item)} {key : ByteArray} {item : Item}
    (ordered : pairs.Pairwise (fun a b => keyLt a.1 b.1)) :
    (pairs.find? (fun p => p.1 = key)).map Prod.snd = some item ↔ (key, item) ∈ pairs := by
  induction ordered with
  | nil => simp
  | @cons first rest above ordered ih =>
    by_cases same : first.1 = key
    · have notIn : (key, item) ∉ rest := by
        intro member
        have strict := above _ member
        change first.1.data.toList < key.data.toList at strict
        rw [same] at strict
        exact List.lt_irrefl _ strict
      obtain ⟨k, v⟩ := first
      change k = key at same
      subst k
      simpa [notIn] using (eq_comm : v = item ↔ item = v)
    · have different : (key, item) ≠ first := fun eq => same (congrArg Prod.fst eq).symm
      simpa only [List.find?_cons, decide_eq_false_iff_not.mpr same, Bool.false_eq_true,
        if_false, List.mem_cons, different, false_or] using ih

def validIdentityPair (p : ByteArray × Item) : Prop :=
  p.1 = KEY_ID ∧ p.2 = .bytes schemeV4

def validSecpPair (p : ByteArray × Item) : Prop :=
  p.1 = keySecp256k1 ∧ ∃ bytes, p.2 = .bytes bytes ∧ bytes.size = 33

private theorem requiredPairMask_cases (pair : ByteArray × Item) :
    requiredPairMask pair.1 pair.2 =
      (if validIdentityPair pair then 1#64 else 0) |||
      (if validSecpPair pair then 2#64 else 0) := by
  classical
  rcases pair with ⟨key, item⟩
  cases item with
  | list => simp [requiredPairMask, validIdentityPair, validSecpPair]
  | bytes bytes =>
    have different : KEY_ID ≠ keySecp256k1 := by
      intro same
      have sizes : KEY_ID.size = keySecp256k1.size := congrArg ByteArray.size same
      exact (by decide : ¬ (2 : Nat) = 9) sizes
    by_cases id : key = KEY_ID ∧ bytes = schemeV4
    · simp [requiredPairMask, validIdentityPair, validSecpPair, id, different]
    · by_cases secp : key = keySecp256k1 ∧ bytes.size = 33 <;>
        simp [requiredPairMask, validIdentityPair, validSecpPair, id, secp, Ne.symm different]

private theorem recordRequiredMask_cases (pairs : List (ByteArray × Item)) :
    recordRequiredMask pairs =
      (if ∃ p ∈ pairs, validIdentityPair p then 1#64 else 0) |||
      (if ∃ p ∈ pairs, validSecpPair p then 2#64 else 0) := by
  classical
  induction pairs with
  | nil => simp [recordRequiredMask]
  | cons p rest ih =>
    simp only [recordRequiredMask, List.foldr_cons] at ih ⊢
    rw [requiredPairMask_cases, ih]
    have mem {P : ByteArray × Item → Prop} :
        (∃ x ∈ p :: rest, P x) ↔ P p ∨ ∃ x ∈ rest, P x := by
      simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
    simp only [mem]
    by_cases a : validIdentityPair p <;> by_cases b : validSecpPair p <;>
      by_cases c : ∃ x ∈ rest, validIdentityPair x <;> by_cases d : ∃ x ∈ rest, validSecpPair x <;>
      simp [a, b, c, d]

theorem recordRequiredMask_complete (record : Enr) (checked : checkKeys record.pairs = .ok ()) :
    recordRequiredMask record.pairs = 3#64 ↔
      record.get KEY_ID = some (.bytes schemeV4) ∧
      ∃ compressed, record.get keySecp256k1 = some (.bytes compressed) ∧ compressed.size = 33 := by
  classical
  have ordered := checkKeys_pairwise checked
  have id : (∃ p ∈ record.pairs, validIdentityPair p) ↔
      record.get KEY_ID = some (.bytes schemeV4) := by
    rw [Enr.get, pairLookup ordered]
    constructor
    · rintro ⟨⟨key, item⟩, mem, matchKey, matchItem⟩
      change key = KEY_ID at matchKey
      change item = .bytes schemeV4 at matchItem
      rwa [← matchKey, ← matchItem]
    · intro mem
      exact ⟨_, mem, rfl, rfl⟩
  have secp : (∃ p ∈ record.pairs, validSecpPair p) ↔
      ∃ compressed, record.get keySecp256k1 = some (.bytes compressed) ∧ compressed.size = 33 := by
    simp only [Enr.get, pairLookup ordered]
    constructor
    · rintro ⟨⟨key, item⟩, mem, matchKey, compressed, matchItem, size⟩
      change key = keySecp256k1 at matchKey
      change item = .bytes compressed at matchItem
      exact ⟨compressed, by rwa [← matchKey, ← matchItem], size⟩
    · rintro ⟨compressed, mem, size⟩
      exact ⟨_, mem, rfl, compressed, rfl, size⟩
  rw [recordRequiredMask_cases]
  simp only [← id, ← secp]
  split <;> split <;> simp_all

private theorem recordPublishedKey_noSecp {pairs : List (ByteArray × Item)}
    (none : ∀ pair ∈ pairs, pair.1 ≠ keySecp256k1) (initial : List UInt8) :
    recordPublishedKey initial pairs = initial := by
  induction pairs generalizing initial with
  | nil => rfl
  | cons pair rest ih =>
    have first := none pair (List.mem_cons_self ..)
    have later := ih (fun p h => none p (List.mem_cons_of_mem _ h)) initial
    have head : publishPairKey initial pair.1 pair.2 = initial := by
      cases item : pair.2 <;> simp [publishPairKey, first]
    change recordPublishedKey (publishPairKey initial pair.1 pair.2) rest = initial
    rw [head]
    exact later

theorem recordPublishedKey_matches (record : Enr) (check : checkKeys record.pairs = .ok ())
    {compressed : ByteArray} (secp : record.get keySecp256k1 = some (.bytes compressed))
    (size : compressed.size = 33) (initial : List UInt8) :
    recordPublishedKey initial record.pairs = compressed.data.toList := by
  have ordered := checkKeys_pairwise check
  have hit : (keySecp256k1, Item.bytes compressed) ∈ record.pairs := (pairLookup ordered).mp secp
  have claim {pairs : List (ByteArray × Item)} (ordered : pairs.Pairwise (fun a b => keyLt a.1 b.1))
      (hit : (keySecp256k1, Item.bytes compressed) ∈ pairs) (initial : List UInt8) :
      recordPublishedKey initial pairs = compressed.data.toList := by
    induction ordered generalizing initial with
    | nil => simp at hit
    | @cons pair rest above _ ih =>
      change recordPublishedKey (publishPairKey initial pair.1 pair.2) rest = compressed.data.toList
      rcases List.mem_cons.mp hit with rfl | later
      · have none : ∀ p ∈ rest, p.1 ≠ keySecp256k1 := by
          intro p member eq
          have impossible := above p member
          change keySecp256k1.data.toList < p.1.data.toList at impossible
          rw [eq] at impossible
          exact List.lt_irrefl _ impossible
        rw [recordPublishedKey_noSecp none]
        simp [publishPairKey, size]
      · exact ih later _
  exact claim ordered hit initial

theorem wirePairAt {wire rows i} {pairs : List (ByteArray × Item)}
    (wf : WellFormed rows wire) (active : i < rows.size)
    (view : (childIndices rows i rows.size).map (itemAt rows wire) = flatten pairs) :
    ∃ key item tail, pairs = (key, item) :: tail ∧ i + 1 < rows.size ∧
      (recordAt rows i).kind = .bytes ∧ wireRowBytes wire (recordAt rows i) = key ∧
      itemAt rows wire (i + 1) = item ∧
      (childIndices rows (i + 1 + (recordAt rows (i + 1)).items) rows.size).map (itemAt rows wire) =
        flatten tail := by
  rw [childIndices, if_pos active, List.map_cons] at view
  cases pairs with
  | nil => contradiction
  | cons pair tail =>
    obtain ⟨key, item⟩ := pair
    change itemAt rows wire i ::
      (childIndices rows (i + max 1 (recordAt rows i).items) rows.size).map (itemAt rows wire) =
      .bytes key :: item :: flatten tail at view
    obtain ⟨head, rest⟩ := List.cons.inj view
    rw [itemAt.eq_def, dif_pos active] at head
    dsimp only at head
    have kind : (recordAt rows i).kind = .bytes := by
      cases k : (recordAt rows i).kind
      · rfl
      · rw [k] at head
        contradiction
    have keyBytes : wireRowBytes wire (recordAt rows i) = key := by
      rw [kind] at head
      exact Item.bytes.inj head
    have items := (wf.record i active).2.2
    rw [kind] at items
    rw [items.1, Nat.max_self] at rest
    have value : i + 1 < rows.size := by
      by_cases existsValue : i + 1 < rows.size
      · exact existsValue
      · rw [childIndices, if_neg existsValue, List.map_nil] at rest
        contradiction
    rw [childIndices, if_pos value, List.map_cons] at rest
    obtain ⟨valueItem, later⟩ := List.cons.inj rest
    rw [Nat.max_eq_right (wf.record (i + 1) value).1] at later
    exact ⟨key, item, tail, rfl, value, kind, keyBytes, valueItem, later⟩


end Discv5.ENRDecode.X86_64
