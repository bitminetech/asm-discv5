import ImportedProofs.Discv5ENRDecode.ARM64CanonicalPairKey
import ImportedProofs.Discv5ENRDecode.ARM64PairExit

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Rlp.Reference
open EthLib.Serialization.Rlp (Item)
open EthLib.Networking.Enr (keyLt readPairs checkKeys)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

inductive CanonicalPairs (wire : ByteArray) (rows : Array Record) :
    Option Record → List Nat → Nat → Prop
  | done (previous : Option Record) : CanonicalPairs wire rows previous [] 0
  | next {previous : Option Record} {key value n : Nat} {tail : List Nat} :
    key < rows.size → value < rows.size → (recordAt rows key).kind = .bytes →
    (∀ prev, previous = some prev →
      keyLt (wireRowBytes wire prev) (wireRowBytes wire (recordAt rows key))) →
    CanonicalPairs wire rows (some (recordAt rows key)) tail n →
    CanonicalPairs wire rows previous (key :: value :: tail) (n + 1)

private theorem offsetNoConfusion (base a b : BitVec 64) (distinct : a ≠ b) :
    base + a ≠ base + b := by
  intro same
  apply distinct
  have shifted : base + a - base = base + b - base := congrArg (· - base) same
  rwa [BitVec.add_comm base a, BitVec.add_sub_cancel, BitVec.add_comm base b, BitVec.add_sub_cancel] at shifted

theorem PairScanResult.canonicalPairs {base target encoded table out stack off wire rows s t n}
    (loan : PairLoan base target encoded table out stack)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (run : PairScanResult base (PairInvariant base target encoded table out stack off wire rows) s n t)
    (auth : t.pc = base + 0x3c8)
    (previous : Option Record)
    (exactKey : exactPreviousKey s previous)
    (previousFit : ∀ r, previous = some r → r.offset + r.length ≤ wire.size) :
    CanonicalPairs wire rows previous (childIndices rows (s.readReg64 .x25).toNat rows.size) n := by
  have within := decode_rowsWithin parsed
  obtain ⟨wf, _⟩ := Discv5.RLPDecode.canonical_table parsed
  induction run generalizing previous with
  | @stop start final inv result _ =>
    cases result with
    | exhausted _ done _ =>
      have count : rows.size < 2 ^ 64 := inv.memory.items.1.2.2.2.2.2.1
      rw [inv.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt count] at done
      rw [childIndices, if_neg (Nat.not_lt.mpr done)]
      exact .done previous
    | keyRejected _ _ _ pc =>
      exact (offsetNoConfusion base _ _ (by decide) (auth.symm.trans pc)).elim
    | valueMissing _ _ _ _ pc =>
      exact (offsetNoConfusion base _ _ (by decide) (auth.symm.trans pc)).elim
    | valueProcessed prepared _ _ _ _ _ effects =>
      by_cases rejected : pairContinuedRejected base prepared
      · have pc : final.pc = base + 0x494 := by simpa only [if_pos rejected] using effects.pc
        exact (offsetNoConfusion base _ _ (by decide) (auth.symm.trans pc)).elim
      · have pc : final.pc = base + 0x12c := by simpa only [if_neg rejected] using effects.pc
        exact (offsetNoConfusion base _ _ (by decide) (auth.symm.trans pc)).elim
  | @next start prepared middle final k inv advanced _ ih =>
    let i := (start.readReg64 .x25).toNat
    have count : rows.size < 2 ^ 64 := inv.memory.items.1.2.2.2.2.2.1
    have active := advanced.1
    rw [inv.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt count] at active
    have next := pairValueIndex_ofTable inv.memory.items inv.count active advanced.2.2.1
    have ⟨kind, ordered⟩ := (pairKeyAccepted_canonical inv within active exactKey previousFit).mp
      advanced.2.1
    have keyItems := (wf.record i active).2.2
    rw [kind] at keyItems
    have valueItems := (wf.record (i + 1) next).1
    have ⟨cursor, _, _, _⟩ := canonicalPairCursor loan wf inv advanced
    have tail := ih auth (some (recordAt rows i)) (exactPreviousKey_afterAdvance loan parsed inv advanced)
      (fun r same => (Option.some.inj same) ▸ within i active)
    change CanonicalPairs wire rows previous (childIndices rows i rows.size) (k + 1)
    rw [childIndices, if_pos active, keyItems.1, Nat.max_self,
      childIndices, if_pos next, Nat.max_eq_right (by omega : 1 ≤ (recordAt rows (i + 1)).items)]
    rw [cursor] at tail
    exact .next active next kind ordered tail

theorem wireRowBytes_item {wire rows i}
    (inside : i < rows.size) (kind : (recordAt rows i).kind = .bytes) :
    itemAt rows wire i = .bytes (wireRowBytes wire (recordAt rows i)) := by
  rw [itemAt.eq_def, dif_pos inside]
  dsimp only
  rw [kind]
  rfl

theorem CanonicalPairs.read {wire rows previous children n}
    (sequence : CanonicalPairs wire rows previous children n) :
    ∃ pairs, readPairs (children.map (itemAt rows wire)) = .ok pairs ∧
      pairs.length = n ∧ checkKeys pairs = .ok () ∧
      ∀ prev, previous = some prev → ∀ item : Item,
        checkKeys ((wireRowBytes wire prev, item) :: pairs) = .ok () := by
  induction sequence with
  | done =>
    exact ⟨[], rfl, rfl, rfl, fun _ _ _ => rfl⟩
  | @next previous key value n tail keyIndex _ kind ordered _ ih =>
    obtain ⟨pairs, read, length, _, checkPrev⟩ := ih
    let current := (wireRowBytes wire (recordAt rows key), itemAt rows wire value)
    have keyItem : itemAt rows wire key = .bytes current.1 := by
      rw [itemAt.eq_def, dif_pos keyIndex]
      dsimp only
      rw [kind]
      rfl
    have check : checkKeys (current :: pairs) = .ok () :=
      checkPrev (recordAt rows key) rfl (itemAt rows wire value)
    refine ⟨current :: pairs, ?_, by simp only [List.length_cons, length], check, ?_⟩
    · simp only [List.map_cons, keyItem, readPairs, read, bind, Except.bind, pure, Except.pure]
      rfl
    · intro prev h item
      have strict := ordered prev h
      change keyLt (wireRowBytes wire prev, item).1 current.1 at strict
      rw [checkKeys, if_pos strict]
      exact check

end Discv5.ENRDecode.ARM64
