import ImportedProofs.Discv5ENRDecode.ARM64PairOutputWords

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Discv5.Zero.ARM64 (Within)
open Rlp.Reference

set_option maxRecDepth 15000
set_option maxHeartbeats 7500000

inductive PairOutputRows (out : BitVec 64) (m : Memory) (rows : Array Record) :
    Nat → List Nat → Nat → Prop
  | done (count : Nat) : PairOutputRows out m rows count [] 0
  | next {count key value n : Nat} {tail : List Nat} :
    pairRowWords m (out + BitVec.ofNat 64 (136 + 24 * count)) (recordAt rows key) (recordAt rows value) →
    PairOutputRows out m rows (count + 1) tail n →
    PairOutputRows out m rows count (key :: value :: tail) (n + 1)

theorem pairFields_notInTail {out q : BitVec 64} {off width : Nat}
    (after : 136 ≤ off) (fit : off + width ≤ 3208)
    (hit : Within (out + BitVec.ofNat 64 off) width q) : ¬ FieldWrites out q := by
  rintro ⟨i, bounds, eq⟩
  have first : Within (out + BitVec.ofNat 64 0) 136 q := by
    refine ⟨i, ?_, ?_⟩
    · rcases bounds with ⟨_, k⟩ | ⟨_, k⟩ <;> omega
    · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using eq
  exact differentSlices (by omega) (by omega) first hit

theorem PairScanResult.outputRows {base target encoded table out stack off wire rows s t n}
    (loan : PairLoan base target encoded table out stack)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (run : PairScanResult base (PairInvariant base target encoded table out stack off wire rows) s n t)
    (auth : t.pc = base + 0x3c8) (fit : (s.readReg64 .x27).toNat + n ≤ 128) :
    PairOutputRows out.base t.mem rows (s.readReg64 .x27).toNat
      (childIndices rows (s.readReg64 .x25).toNat rows.size) n := by
  have within := decode_rowsWithin parsed
  obtain ⟨wf, _⟩ := Discv5.RLPDecode.canonical_table parsed
  induction run with
  | @stop start final inv result _ =>
    have offNe (x : BitVec 64) (different : (0x3c8 : BitVec 64) ≠ x) (pc : final.pc = base + x) : False :=
      different ((BitVec.add_right_inj base).mp (auth.symm.trans pc))
    cases result with
    | exhausted _ done _ =>
      have count : rows.size < 2 ^ 64 := inv.memory.items.1.2.2.2.2.2.1
      rw [inv.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt count] at done
      rw [childIndices, if_neg (Nat.not_lt.mpr done)]
      exact .done _
    | keyRejected _ _ _ pc => exact (offNe _ (by decide) pc).elim
    | valueMissing _ _ _ _ pc => exact (offNe _ (by decide) pc).elim
    | valueProcessed prepared _ _ _ _ _ result =>
      by_cases rejected : pairContinuedRejected base prepared
      · exact (offNe 0x494 (by decide) (by simpa only [if_pos rejected] using result.pc)).elim
      · exact (offNe 0x12c (by decide) (by simpa only [if_neg rejected] using result.pc)).elim
  | @next start prepared middle final k inv advance tail ih =>
    let i := (start.readReg64 .x25).toNat
    let count := (start.readReg64 .x27).toNat
    have rowLimit : rows.size < 2 ^ 64 := inv.memory.items.1.2.2.2.2.2.1
    have active := advance.1
    rw [inv.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt rowLimit] at active
    have next := pairValueIndex_ofTable inv.memory.items inv.count active advance.2.2.1
    have row := currentPairTableRow inv.memory.items inv.memory.tableRead inv.atTable active
    have bytes : (recordAt rows i).kind = .bytes := by
      have tag := advance.2.1.1
      rw [row.kind] at tag
      rw [recordAt, Array.getElem?_eq_getElem active]
      by_contra bad
      change rows[i].kind ≠ .bytes at bad
      change (if rows[i].kind = .bytes then 1#64 else 2#64) = 1#64 at tag
      rw [if_neg bad] at tag
      exact (by decide : 2#64 ≠ 1#64) tag
    have keyItems := (wf.record i active).2.2
    rw [bytes] at keyItems
    have valueItems := (wf.record (i + 1) next).1
    have ⟨cursor, _, _, incremented⟩ := canonicalPairCursor loan wf inv advance
    have first := pairAdvanceOutput_words loan inv within advance
    have kept : ∀ q, Within (out.base + BitVec.ofNat 64 (136 + 24 * count)) 20 q →
        final.mem.cells q = middle.mem.cells q := by
      intro q hit
      have startBound : count + (k + 1) ≤ 128 := fit
      apply tail.keepsOutputByte loan auth q
      · exact sliceInRegion loan.outValid (Nat.le_trans (by omega : 136 + 24 * count + 20 ≤ 3208) loan.outFit) hit
      · exact pairFields_notInTail (by omega) (by omega) hit
      · intro j small
        rw [incremented]
        exact differentSlices (by omega) (by omega) hit
    have physical := ih auth (by rw [incremented]; omega)
    rw [cursor, incremented] at physical
    change PairOutputRows out.base final.mem rows count (childIndices rows i rows.size) (k + 1)
    rw [childIndices, if_pos active, keyItems.1, Nat.max_self, childIndices, if_pos next,
      Nat.max_eq_right (by omega : 1 ≤ (recordAt rows (i + 1)).items)]
    exact .next (PairSpanWords.transfer first kept) physical

end Discv5.ENRDecode.ARM64
