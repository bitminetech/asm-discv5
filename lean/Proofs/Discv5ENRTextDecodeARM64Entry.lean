import Proofs.Discv5ENRTextDecodeARM64Validate

set_option linter.unusedSimpArgs false

namespace Discv5.ENRTextDecode.ARM64

open Arm64 Discv5.Baseline

def bodyStart (s : State) : Address := textStart s + 4#64
def bodyCount (s : State) : Nat := (count s).toNat - 4
def bodyBytes (s : State) : List (BitVec 8) := readBytes s.mem (bodyStart s) (bodyCount s)
def prefixGood (s : State) : Prop := s.mem.read32 (textStart s) = 0x3a726e65#32
def headerGood (s : State) : Prop := 4 ≤ (count s).toNat ∧ prefixGood s ∧ bodyCount s % 4 ≠ 1

instance (s : State) : Decidable (prefixGood s) := inferInstanceAs (Decidable (_ = _))
instance (s : State) : Decidable (headerGood s) := inferInstanceAs (Decidable (_ ∧ _))

def entryTrace (s : State) : List Access :=
  plainTrace s.pc [0, 4] ++ [read s.pc 8 (text s + 16#64) 8] ++ plainTrace s.pc [12, 16] ++
  if (count s).toNat < 4 then [] else
    [read s.pc 20 (text s + 8#64) 8, plain s.pc 24, read s.pc 28 (textStart s) 4] ++
    plainTrace s.pc [32,36,40,44,48,52] ++
    if prefixGood s then plainTrace s.pc [56,60,64,68] ++
      (if bodyCount s % 4 = 1 then [] else [plain s.pc 72])
    else []

private theorem count_bound {s : State} (entry : Entry s) : (count s).toNat < 2^62 := by
  have bound := entry.userExtent
  have size := entry.layout.2
  omega

theorem body_bound {s : State} (entry : Entry s) : bodyCount s < 2^62 := by
  have h := count_bound entry
  unfold bodyCount
  omega

theorem body_readable {s : State} (entry : Entry s) (i : Nat) (inside : i < bodyCount s) :
    s.mem.canRead (bodyStart s + BitVec.ofNat 64 i) 1 = true := by
  unfold bodyStart
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply entry.charactersReadable
  unfold bodyCount at inside
  omega

private theorem body_word (s : State) (large : 4 ≤ (count s).toNat) :
    count s - 4#64 = BitVec.ofNat 64 (bodyCount s) := by
  apply BitVec.eq_of_toNat_eq
  have h := (count s).isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, bodyCount]
  omega

theorem prefix_matches (s : State) : prefixGood s ↔
    s.mem.read8 (textStart s) = 101#8 ∧ s.mem.read8 (textStart s + 1#64) = 110#8 ∧
      s.mem.read8 (textStart s + 2#64) = 114#8 ∧ s.mem.read8 (textStart s + 3#64) = 58#8 := by
  unfold prefixGood Memory.read32
  simp only [BitVec.add_zero]
  change (_ : BitVec 32) = (((58#8 ++ 114#8) ++ 110#8) ++ 101#8) ↔ _
  have inject {m n : Nat} {a b : BitVec m} {c d : BitVec n} : a ++ c = b ++ d ↔ a = b ∧ c = d := by
    constructor
    · intro h
      exact ⟨by simpa only [BitVec.extractLsb'_append_eq_left] using congrArg (fun x : BitVec (m+n) => x.extractLsb' n m) h,
        by simpa only [BitVec.extractLsb'_append_eq_right] using congrArg (fun x : BitVec (m+n) => x.extractLsb' 0 n) h⟩
    · rintro ⟨rfl,rfl⟩
      rfl
  simp only [inject]
  constructor
  · rintro ⟨⟨⟨c, r⟩, n⟩, e⟩
    exact ⟨e,n,r,c⟩
  · rintro ⟨e,n,r,c⟩
    exact ⟨⟨⟨c,r⟩,n⟩,e⟩

set_option maxRecDepth 20000 in
theorem reference_payload (s : State) :
    payload (inputBytes s) = if headerGood s then (bodyBytes s).mapM alphabet else none := by
  by_cases small : (count s).toNat < 4
  · have notHeader : ¬headerGood s := fun h => (Nat.not_lt_of_ge h.1) small
    rw [if_neg notHeader]
    have n : (count s).toNat = 0 ∨ (count s).toNat = 1 ∨ (count s).toNat = 2 ∨ (count s).toNat = 3 := by omega
    unfold inputBytes
    rcases n with n | n | n | n <;> rw [n] <;> rfl
  · have splitCount : (count s).toNat = 4 + bodyCount s := by unfold bodyCount; omega
    have front := Discv5.Copy.ARM64.readBytes_append s.mem (textStart s) 4 (bodyCount s)
    rw [← splitCount] at front
    change payload (Discv5.Copy.ARM64.readBytes s.mem (textStart s) (count s).toNat) = _
    rw [front]
    have middle : (bodyBytes s).length = bodyCount s := Discv5.Copy.ARM64.readBytes_length s.mem (bodyStart s) (bodyCount s)
    change (if _ ∧ _ ∧ _ ∧ _ ∧ (bodyBytes s).length % 4 ≠ 1 then _ else _) = _
    simp only [middle]
    have large : 4 ≤ (count s).toNat := Nat.le_of_not_gt small
    simp only [headerGood, prefix_matches, large, true_and]
    have a1 : textStart s + 1#64 + 1#64 = textStart s + 2#64 := off_add _ 1 1
    have a2 : textStart s + 2#64 + 1#64 = textStart s + 3#64 := off_add _ 2 1
    have one : (1 : Address) = 1#64 := rfl
    simp only [one,a1,a2, and_assoc, Discv5.Copy.ARM64.readBytes, List.nil_append, bodyBytes,bodyStart]
    rfl


theorem outcome (s : State) :
    result s = if headerGood s then
        match (bodyBytes s).mapM alphabet with
        | none => .invalidText
        | some sextets => if 24 + 3 * bodyCount s / 4 ≤ (size s).toNat
          then .decoded (groups sextets) else .smallBuffer
      else .invalidText := by
  unfold result reference
  rw [reference_payload]
  by_cases good : headerGood s
  · simp only [if_pos good]
    cases valid : (bodyBytes s).mapM alphabet with
    | none => rfl
    | some sextets =>
      change (if 24 + (groups sextets).length ≤ (size s).toNat then Result.decoded (groups sextets) else Result.smallBuffer) = _
      rw [groups_length, map_alphabet_length valid]
      unfold bodyBytes
      rw [Discv5.Copy.ARM64.readBytes_length]
  · simp only [if_neg good]


private theorem guard_minimum {s : State} (entry : Entry s) :
    ∃ t, Retires s.pc s (plainTrace s.pc [0,4] ++ [read s.pc 8 (text s + 16#64) 8] ++ plainTrace s.pc [12,16]) t ∧
      Cursor s.pc (if (count s).toNat < 4 then 84 else 5) t ∧
      t.mem = s.mem ∧ reg t 0 = 5#64 ∧ reg t 1 = record s ∧ reg t 3 = count s ∧ reg t 9 = text s := by
  let base := s.pc
  have start : Cursor base 0 s := ⟨entry.image, entry.running, by simp [sitePC,base]⟩
  let a := set s 9 (reg s 0) (sitePC base 1)
  obtain ⟨ra, ca⟩ := step_0 start
  let b := set a 0 5 (sitePC base 2)
  obtain ⟨rb, cb⟩ := step_1 ca
  have ptr : reg b 9 + 16#64 = text s + 16#64 := by
    dsimp only [b,a]
    simp (discharger := decide) only [reg_set_same, reg_set_other]
    rfl
  let c := set b 3 (count s) (sitePC base 3)
  obtain ⟨rc, cc⟩ := load64 cb (j := 3) 3 9 16#64 rfl rfl (by unfold writable; decide) _ ptr entry.countReadable
  let d := (c.setPState (AddWithCarry64 (reg c 3) (~~~(4#64)) true).2).setPC (sitePC base 4)
  obtain ⟨rd, cd⟩ := step_3 cc
  have lengthFlag : ConditionHolds .CC d.pstate = decide ((count s).toNat < 4) := by
    change ConditionHolds .CC (AddWithCarry64 (reg c 3) (~~~(4#64)) true).2 = _
    rw [reg_set_same b 3 _ _ (by decide), compare_cc64]
    rfl
  have d0 : reg d 0 = 5#64 := by
    dsimp only [d,c,b,a]
    simp (discharger := decide) only [reg_flags,reg_pc,reg_set_same,reg_set_other]
    rfl
  have d1 : reg d 1 = record s := by
    dsimp only [d,c,b,a]
    simp (discharger := decide) only [reg_flags,reg_pc,reg_set_other]
    rfl
  have d3 : reg d 3 = count s := by
    dsimp only [d,c]
    simp (discharger := decide) only [reg_flags,reg_pc,reg_set_same]
  have d9 : reg d 9 = text s := by
    dsimp only [d,c,b,a]
    simp (discharger := decide) only [reg_flags,reg_pc,reg_set_same,reg_set_other]
    rfl
  by_cases small : (count s).toNat < 4
  · have take : ConditionHolds .CC d.pstate = true := by rw [lengthFlag, decide_eq_true small]
    obtain ⟨re,ce⟩ := branch cd 84 5 .CC 320 rfl rfl rfl true take
    exact ⟨d.setPC (sitePC base 84), ra.trans (rb.trans (rc.trans (rd.trans re))),
      by rw [if_pos small]; exact ce, rfl, d0,d1,d3,d9⟩
  · have take : ConditionHolds .CC d.pstate = false := by rw [lengthFlag, decide_eq_false small]
    obtain ⟨re,ce⟩ := branch cd 84 5 .CC 320 rfl rfl rfl false take
    exact ⟨d.setPC (sitePC base 5), ra.trans (rb.trans (rc.trans (rd.trans re))),
      by rw [if_neg small]; exact ce, rfl, d0,d1,d3,d9⟩

private theorem read_prefix {initial s : State} (entry : Entry initial) (start : Cursor initial.pc 5 s)
    (memory : s.mem = initial.mem) (origin : reg s 9 = text initial) (large : 4 ≤ (count initial).toNat) :
    ∃ t, Retires initial.pc s [read initial.pc 20 (text initial + 8#64) 8, plain initial.pc 24,
      read initial.pc 28 (textStart initial) 4] t ∧ Cursor initial.pc 8 t ∧
      t.mem = s.mem ∧ reg t 0 = reg s 0 ∧ reg t 1 = reg s 1 ∧ reg t 2 = bodyStart initial ∧
      reg t 3 = reg s 3 ∧ reg t 10 = (initial.mem.read32 (textStart initial)).zeroExtend 64 := by
  let base := initial.pc
  have ptr : reg s 9 + 8#64 = text initial + 8#64 := by rw [origin]
  have allowed : s.mem.canRead (text initial + 8#64) 8 = true := memory.symm ▸ entry.offsetReadable
  let f := set s 2 (s.mem.read64 (text initial + 8#64)) (sitePC base 6)
  obtain ⟨rf, cf⟩ := load64 start (j := 6) 2 9 8#64 rfl rfl (by unfold writable; decide) _ ptr allowed
  let g := set f 2 (reg f 9 + reg f 2) (sitePC base 7)
  obtain ⟨rg, cg⟩ := step_6 cf
  have pointer : reg g 2 = textStart initial := by
    dsimp only [g,f]
    simp (discharger := decide) only [reg_set_same,reg_set_other,origin,memory]
    rfl
  have need : g.mem.canRead (textStart initial) 4 = true := memory.symm ▸ entry.prefixReadable large
  obtain ⟨rh,ch⟩ := prefix_load cg (textStart initial) pointer need
  let h := set (g.writeReg64 .x2 (bodyStart initial)) 10
    ((g.mem.read32 (textStart initial)).zeroExtend 64) (sitePC base 8)
  refine ⟨h,rf.trans (rg.trans rh),ch,rfl,?_,?_,?_,?_,?_⟩
  · dsimp only [h,g,f]
    simp (discharger := decide) only [reg_set_other,reg_written]
    rfl
  · dsimp only [h,g,f]
    simp (discharger := decide) only [reg_set_other,reg_written]
    rfl
  · dsimp only [h]
    simp (discharger := decide) only [reg_set_other,reg_written]
    rfl
  · dsimp only [h,g,f]
    simp (discharger := decide) only [reg_set_other,reg_written]
    rfl
  · dsimp only [h]
    rw [reg_set_same _ _ _ _ (by decide), show g.mem = s.mem from rfl,memory]

private theorem check_prefix {initial s : State} (start : Cursor initial.pc 8 s)
    (prefixValue : reg s 10 = (initial.mem.read32 (textStart initial)).zeroExtend 64) :
    ∃ t, Retires initial.pc s (plainTrace initial.pc [32,36,40,44,48,52]) t ∧
      Cursor initial.pc (if prefixGood initial then 14 else 84) t ∧
      t.mem = s.mem ∧ reg t 0 = reg s 0 ∧ reg t 1 = reg s 1 ∧ reg t 2 = reg s 2 ∧ reg t 3 = reg s 3 := by
  let base := initial.pc
  let p := set s 11 28261 (sitePC base 9)
  obtain ⟨rp,cp⟩ := step_8 start
  let q := set p 11 ((reg p 11 &&& (~~~(0xffff#64 <<< 16))) ||| (14962#64 <<< 16)) (sitePC base 10)
  obtain ⟨rq,cq⟩ := step_9 cp
  let v := set q 11 (reg q 11 &&& (~~~(0xffff#64 <<< 32))) (sitePC base 11)
  obtain ⟨rv,cv⟩ := step_10 cq
  let u := set v 11 (reg v 11 &&& (~~~(0xffff#64 <<< 48))) (sitePC base 12)
  obtain ⟨ru,cu⟩ := step_11 cv
  let w := (u.setPState (AddWithCarry32 ((reg u 10).truncate 32) (~~~((reg u 11).truncate 32)) true).2).setPC (sitePC base 13)
  obtain ⟨rw0,cw⟩ := step_12 cu
  have prefixFlag : ConditionHolds .NE w.pstate = decide (¬prefixGood initial) := by
    change (!ConditionHolds .EQ (AddWithCarry32 ((reg u 10).truncate 32) (~~~((reg u 11).truncate 32)) true).2) = _
    dsimp only [u,v,q,p]
    simp (discharger := decide) only [reg_set_same,reg_set_other,compare_eq32,BitVec.truncate,BitVec.zeroExtend,
      BitVec.setWidth_setWidth_of_le,BitVec.setWidth_setWidth_of_le,BitVec.setWidth_eq]
    rw [prefixValue]
    simp only [BitVec.truncate,BitVec.zeroExtend,BitVec.setWidth_setWidth_of_le,BitVec.setWidth_setWidth_of_le,BitVec.setWidth_eq]
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
    change (!decide (initial.mem.read32 (textStart initial) = 0x3a726e65#32)) = decide (¬prefixGood initial)
    by_cases yes : prefixGood initial
    · have same : initial.mem.read32 (textStart initial) = 0x3a726e65#32 := yes
      simp [same,yes]
    · have different : initial.mem.read32 (textStart initial) ≠ 0x3a726e65#32 := yes
      simp [different,yes]
  have chain := rp.trans (rq.trans (rv.trans (ru.trans rw0)))
  by_cases good : prefixGood initial
  · have flag : ConditionHolds .NE w.pstate = false := by rw [prefixFlag]; simp [good]
    obtain ⟨rr,cr⟩ := branch cw 84 14 .NE 284 rfl rfl rfl false flag
    refine ⟨w.setPC (sitePC base 14),chain.trans rr,by rw [if_pos good]; exact cr,rfl,?_,?_,?_,?_⟩
    all_goals
      dsimp only [w,u,v,q,p]
      simp (discharger := decide) only [reg_pc,reg_flags,reg_set_other]
  · have flag : ConditionHolds .NE w.pstate = true := by rw [prefixFlag,decide_eq_true good]
    obtain ⟨rr,cr⟩ := branch cw 84 14 .NE 284 rfl rfl rfl true flag
    refine ⟨w.setPC (sitePC base 84),chain.trans rr,by rw [if_neg good]; exact cr,rfl,?_,?_,?_,?_⟩
    all_goals
      dsimp only [w,u,v,q,p]
      simp (discharger := decide) only [reg_pc,reg_flags,reg_set_other]

private theorem check_remainder {initial s : State} (entry : Entry initial) (start : Cursor initial.pc 14 s)
    (large : 4 ≤ (count initial).toNat) (length : reg s 3 = count initial) :
    ∃ t, Retires initial.pc s (plainTrace initial.pc [56,60,64,68] ++
        if bodyCount initial % 4 = 1 then [] else [plain initial.pc 72]) t ∧
      Cursor initial.pc (if bodyCount initial % 4 = 1 then 84 else 19) t ∧
      t.mem = s.mem ∧ reg t 0 = reg s 0 ∧ reg t 1 = reg s 1 ∧ reg t 2 = reg s 2 ∧
      reg t 3 = BitVec.ofNat 64 (bodyCount initial) ∧ (bodyCount initial % 4 ≠ 1 → reg t 10 = 0#64) := by
  let base := initial.pc
  let w14 := set s 3 (reg s 3 - 4#64) (sitePC base 15)
  obtain ⟨r14,c14⟩ := step_14 start
  have w14count : reg w14 3 = BitVec.ofNat 64 (bodyCount initial) := by
    dsimp only [w14]
    rw [reg_set_same _ _ _ _ (by decide),length,body_word initial large]
  let w15 := set w14 9 (reg w14 3 &&& 3#64) (sitePC base 16)
  obtain ⟨r15,c15⟩ := step_15 c14
  let w16 := (w15.setPState (AddWithCarry64 (reg w15 9) (~~~(1#64)) true).2).setPC (sitePC base 17)
  obtain ⟨r16,c16⟩ := step_16 c15
  have remFlag : ConditionHolds .EQ w16.pstate = decide (bodyCount initial % 4 = 1) := by
    change ConditionHolds .EQ (AddWithCarry64 (reg w15 9) (~~~(1#64)) true).2 = _
    rw [compare_eq64, reg_set_same _ _ _ _ (by decide),w14count]
    have fit := body_bound entry
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show bodyCount initial < 2^64 by omega)]
    change (bodyCount initial &&& (2^2 - 1)) = 1 ↔ _
    rw [Nat.and_two_pow_sub_one_eq_mod]
  have continuation := r14.trans (r15.trans r16)
  have z0 : reg w16 0 = reg s 0 := by
    dsimp only [w16,w15,w14]
    simp (discharger := decide) only [reg_flags,reg_pc,reg_set_other]
  have z1 : reg w16 1 = reg s 1 := by
    dsimp only [w16,w15,w14]
    simp (discharger := decide) only [reg_flags,reg_pc,reg_set_other]
  have z2 : reg w16 2 = reg s 2 := by
    dsimp only [w16,w15,w14]
    simp (discharger := decide) only [reg_flags,reg_pc,reg_set_other]
  have z3 : reg w16 3 = BitVec.ofNat 64 (bodyCount initial) := by
    dsimp only [w16,w15]
    simpa (discharger := decide) only [reg_flags,reg_pc,reg_set_other] using w14count
  by_cases wrong : bodyCount initial % 4 = 1
  · have take : ConditionHolds .EQ w16.pstate = true := by rw [remFlag,decide_eq_true wrong]
    obtain ⟨r17,c17⟩ := branch c16 84 18 .EQ 268 rfl rfl rfl true take
    refine ⟨w16.setPC (sitePC base 84), ?_, (by rw [if_pos wrong]; exact c17), rfl, z0,z1,z2,z3,fun h => (h wrong).elim⟩
    simpa only [plainTrace,List.map_cons,List.map_nil,if_pos wrong,List.append_nil] using continuation.trans r17
  have take : ConditionHolds .EQ w16.pstate = false := by rw [remFlag,decide_eq_false wrong]
  let w17 := w16.setPC (sitePC base 18)
  obtain ⟨r17,c17⟩ := branch c16 84 18 .EQ 268 rfl rfl rfl false take
  obtain ⟨r18,c18⟩ := step_18 c17
  refine ⟨set w17 10 0 (sitePC base 19), ?_, (by rw [if_neg wrong]; exact c18), rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [plainTrace,List.map_cons,List.map_nil,if_neg wrong] using
      continuation.trans (r17.trans r18)
  · simpa (discharger := decide) only [w17,reg_pc,reg_set_other] using z0
  · simpa (discharger := decide) only [w17,reg_pc,reg_set_other] using z1
  · simpa (discharger := decide) only [w17,reg_pc,reg_set_other] using z2
  · simpa (discharger := decide) only [w17,reg_pc,reg_set_other] using z3
  · exact fun _ => reg_set_same _ _ _ _ (by decide)

theorem enter {s : State} (entry : Entry s) :
    ∃ t, Retires s.pc s (entryTrace s) t ∧
      Cursor s.pc (if headerGood s then 19 else 84) t ∧
      t.mem = s.mem ∧ reg t 0 = 5#64 ∧ reg t 1 = record s ∧
      (headerGood s → reg t 2 = bodyStart s ∧ reg t 3 = BitVec.ofNat 64 (bodyCount s) ∧ reg t 10 = 0#64) := by
  obtain ⟨a,ra,ca,am,a0,a1,a3,a9⟩ := guard_minimum entry
  by_cases small : (count s).toNat < 4
  · have bad : ¬headerGood s := fun h => (Nat.not_lt_of_ge h.1) small
    rw [if_pos small] at ca
    refine ⟨a,?_,?_,am,a0,a1,fun h => (bad h).elim⟩
    · simpa only [entryTrace,if_pos small,List.append_nil] using ra
    · rw [if_neg bad]
      exact ca
  rw [if_neg small] at ca
  have large := Nat.le_of_not_gt small
  obtain ⟨b,rb,cb,bm,b0,b1,b2,b3,b10⟩ := read_prefix entry ca am a9 large
  obtain ⟨c,rc,cc,cm,c0,c1,c2,c3⟩ := check_prefix cb b10
  by_cases good : prefixGood s
  case neg =>
    have bad : ¬headerGood s := fun h => good h.2.1
    rw [if_neg good] at cc
    refine ⟨c,?_,?_,cm.trans (bm.trans am),c0.trans (b0.trans a0),c1.trans (b1.trans a1),
      fun h => (bad h).elim⟩
    · simpa only [entryTrace,if_neg small,if_neg good,List.append_nil,List.append_assoc] using ra.trans (rb.trans rc)
    · rw [if_neg bad]
      exact cc
  rw [if_pos good] at cc
  obtain ⟨d,rd,cd,dm,d0,d1,d2,d3,d10⟩ := check_remainder entry cc large (c3.trans (b3.trans a3))
  refine ⟨d,?_,?_,dm.trans (cm.trans (bm.trans am)),d0.trans (c0.trans (b0.trans a0)),
    d1.trans (c1.trans (b1.trans a1)),fun h => ⟨d2.trans (c2.trans b2),d3,d10 h.2.2⟩⟩
  · simpa only [entryTrace,if_neg small,if_pos good,List.append_assoc] using ra.trans (rb.trans (rc.trans rd))
  · by_cases wrong : bodyCount s % 4 = 1
    · have bad : ¬headerGood s := fun h => h.2.2 wrong
      rw [if_neg bad]
      simpa only [if_pos wrong] using cd
    · have checked : headerGood s := ⟨large,good,wrong⟩
      rw [if_pos checked]
      simpa only [if_neg wrong] using cd

end Discv5.ENRTextDecode.ARM64
