import ImportedProofs.Discv5ENRDecode.ARM64LockedPairSyntax
import ImportedProofs.Discv5ENRDecode.ARM64PairAuthentication

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open scoped Classical
open EthLib.Serialization.Rlp (Item)
open EthLib.Networking.Enr (Enr KEY_ID keyLt checkKeys)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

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

theorem ParserContinuation.requiredFields {base target encoded table out stack off wire returned t}
    (loan : PairLoan base target encoded table out stack)
    (cont : ParserContinuation base target encoded table out stack off wire returned t)
    (auth : t.pc = base + 0x3c8) (bounded : wire.size ≤ 300)
    (required : t.readReg64 .x28 = 3) :
    ∃ record : Enr, ∃ rows : Array Rlp.Reference.Record, ∃ compressed,
      Discv5.RLPDecode.reference .enr wire = .ok rows ∧ acceptedPrefix wire rows ∧
      record.signature.size = 64 ∧
      record.seq = UInt64.ofNat (tableSequenceNumber wire rows) ∧
      record.pairs.length = (t.readReg64 .x27).toNat ∧
      EthLib.Networking.Enr.decode wire = .ok record ∧
      record.get KEY_ID = some (.bytes schemeV4) ∧
      record.get keySecp256k1 = some (.bytes compressed) ∧ compressed.size = 33 ∧
      publishedKeyBytes t.mem out.base = compressed.data.toList := by
  obtain ⟨record, rows, parsed, prefixOK, size, seq, count, check, mask, ⟨initial, keyBytes⟩, decoded⟩ :=
    cont.lockedRecord loan auth bounded
  have maskOK : recordRequiredMask record.pairs = 3#64 := mask.symm.trans required
  obtain ⟨id, point, secp, pointSize⟩ := (recordRequiredMask_complete record check).mp maskOK
  have member : (KEY_ID, Item.bytes schemeV4) ∈ record.pairs := by
    unfold Enr.get at id
    exact (pairLookup (checkKeys_pairwise check)).mp id
  have someId : record.pairs.any (·.1 = KEY_ID) = true :=
    List.any_eq_true.mpr ⟨(KEY_ID, Item.bytes schemeV4), member, by simp⟩
  rw [if_pos someId] at decoded
  exact ⟨record, rows, point, parsed, prefixOK, size, seq, count, decoded, id, secp, pointSize,
    keyBytes.trans (recordPublishedKey_matches record check secp pointSize initial)⟩

theorem ParserContinuation.authentication {base target encoded table out stack off wire returned t}
    (loan : PairLoan base target encoded table out stack)
    (cont : ParserContinuation base target encoded table out stack off wire returned t)
    (auth : t.pc = base + 0x3c8) :
    ∃ rows n, Discv5.RLPDecode.reference .enr wire = .ok rows ∧ acceptedPrefix wire rows ∧
      PairAuthentication base target encoded table out stack off wire rows returned t n := by
  have excludes : base + 0x3c8 ≠ base + 0x494 := by
    intro same
    have shifted := (BitVec.add_right_inj base).mp same
    exact (by decide : (0x3c8#64) ≠ 0x494#64) shifted
  cases cont with
  | malformed _ _ pc => exact (excludes (auth.symm.trans pc)).elim
  | «prefix» _ _ _ pc => exact (excludes (auth.symm.trans pc)).elim
  | pairs rows start n parsed prefixOK _ _ _ count _ input scratch mem scan =>
    exact ⟨rows, n, parsed, prefixOK, scan.authentication loan auth input scratch count mem⟩

theorem ParserContinuation.missingRequiredFields {base target encoded table out stack off wire returned t}
    (loan : PairLoan base target encoded table out stack)
    (cont : ParserContinuation base target encoded table out stack off wire returned t)
    (auth : t.pc = base + 0x3c8) (bounded : wire.size ≤ 300)
    (missing : t.readReg64 .x28 ≠ 3) (capacity : Nat) (enough : 10240 ≤ capacity)
    (decompress : List UInt8 → Option (List UInt8))
    (verify : List UInt8 → List UInt8 → List UInt8 → Bool) :
    referenceUsing (checkV4Using decompress verify) capacity wire = .invalidRecord := by
  obtain ⟨record, _, _, _, _, _, _, check, mask, _, decoded⟩ := cont.lockedRecord loan auth bounded
  have maskBad : recordRequiredMask record.pairs ≠ 3#64 := mask ▸ missing
  unfold referenceUsing
  rw [if_neg (Nat.not_lt.mpr enough), decoded]
  by_cases someId : record.pairs.any (·.1 = KEY_ID) = true
  · rw [if_pos someId]
    change (match checkV4Using decompress verify record with
      | none => Outcome.invalidRecord | some r => Outcome.checked r) = .invalidRecord
    suffices rejected : checkV4Using decompress verify record = none by rw [rejected]
    unfold checkV4Using
    split
    · rfl
    · split
      · rfl
      next id =>
        have id := not_ne_iff.mp id
        cases key : record.get keySecp256k1 with
        | none => simp only [bind, Option.bind]
        | some item =>
          cases item with
          | list => simp only [bind, Option.bind]
          | bytes point =>
            have badSize : point.size ≠ 33 := by
              intro size
              exact maskBad ((recordRequiredMask_complete record check).mpr ⟨id, point, key, size⟩)
            simp only [bind, Option.bind, if_pos badSize]
  · rw [if_neg someId]
    rfl

end Discv5.ENRDecode.ARM64
