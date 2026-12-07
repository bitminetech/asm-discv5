import Proofs.Discv5ENRTextDecodeARM64Entry

set_option linter.unusedSimpArgs false

namespace Discv5.ENRTextDecode.ARM64

open Arm64 Discv5.Baseline

def room (s : State) : Prop := 24 + 3 * bodyCount s / 4 ≤ (size s).toNat
instance (s : State) : Decidable (room s) := inferInstanceAs (Decidable (_ ≤ _))

def capacityTrace (s : State) : List Access :=
  plainTrace s.pc [148,152,156,160] ++ [read s.pc 164 (record s) 8] ++ plainTrace s.pc [168,172] ++
  if (size s).toNat < 24 then [] else plainTrace s.pc [176,180] ++
    (if room s then plainTrace s.pc [184,188,192,196] else [])

private theorem size_calc (n : Nat) (bound : n < 2^62) :
    (BitVec.ofNat 64 n * 3#64) >>> 2 = BitVec.ofNat 64 (3*n/4) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  change (n % 2^64 * 3 % 2^64) / 4 = 3 * n / 4 % 2^64
  rw [Nat.mod_eq_of_lt (show n < 2^64 by omega), Nat.mod_eq_of_lt (show n*3 < 2^64 by omega),
    Nat.mod_eq_of_lt (show 3*n/4 < 2^64 by omega), Nat.mul_comm n]

private theorem room_case {s : State} (enough : 24 ≤ (size s).toNat) :
    (size s - 24#64).toNat < 3 * bodyCount s / 4 ↔ ¬room s := by
  have hi := (size s).isLt
  simp only [room, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

private theorem step42 {base : Address} {s : State} (start : Cursor base 42 s) :
    let pstate := (AddWithCarry64 (reg s 10) (~~~(24#64)) true).2
    let t := (set s 10 (reg s 10 - 24#64) (sitePC base 43)).setPState pstate
    Retires base s [plain base 168] t ∧ Cursor base 43 t := by
  have frame : Preserves s ((set s 10 (reg s 10 - 24#64) (sitePC base 43)).setPState
      (AddWithCarry64 (reg s 10) (~~~(24#64)) true).2) :=
    (set_frame s 10 (reg s 10 - 24#64) (sitePC base 43) (by unfold writable; decide)).trans ⟨rfl,fun _ _ => rfl⟩
  refine ⟨retire_at start.loaded start.running 42 start.pc ?_ frame rfl ?_,
    ⟨start.loaded, start.running,rfl⟩⟩
  · change Access.mk s.pc none none = _
    rw [start.pc]
    rfl
  · have advance : s.pc + 4#64 = sitePC base 43 := by rw [start.pc,site_add base 42 43 4#64 rfl]
    have sub := Discv5.RLPHeader.ARM64.sub64 (reg s 10) (24#64)
    change (AddWithCarry64 (reg s 10) (~~~(24#64)) true).1 = _ at sub
    change (s.writeReg64 (.gpr 10) (AddWithCarry64 (reg s 10) (~~~(24#64)) true).1
      |>.setPState (AddWithCarry64 (reg s 10) (~~~(24#64)) true).2).advancePC = _
    rw [sub]
    simp [set,State.advancePC,State.setPC,State.setPState,State.writeReg64,advance]


private theorem prepare_capacity {initial u : State} (entry : Entry initial) (start : Cursor initial.pc 37 u)
    (mem : u.mem = initial.mem) (atRecord : reg u 1 = record initial)
    (amount : reg u 3 = BitVec.ofNat 64 (bodyCount initial)) :
    ∃ t, Retires initial.pc u (plainTrace initial.pc [148,152,156,160] ++ [read initial.pc 164 (record initial) 8]) t ∧
      Cursor initial.pc 42 t ∧ t.mem = u.mem ∧
      reg t 0 = 1#64 ∧ reg t 1 = reg u 1 ∧ reg t 2 = reg u 2 ∧ reg t 3 = reg u 3 ∧
      reg t 9 = BitVec.ofNat 64 (3 * bodyCount initial / 4) ∧ reg t 10 = size initial := by
  let base := initial.pc
  let a := set u 9 3 (sitePC base 38)
  obtain ⟨ra,ca⟩ := step_37 start
  let b := set a 9 (reg a 3 * reg a 9) (sitePC base 39)
  obtain ⟨rb,cb⟩ := step_38 ca
  let c := set b 9 (reg b 9 >>> 2) (sitePC base 40)
  obtain ⟨rc,cc⟩ := step_39 cb
  let d := set c 0 1 (sitePC base 41)
  obtain ⟨rd,cd⟩ := step_40 cc
  have pointer : reg d 1 + 0#64 = record initial := by
    dsimp only [d,c,b,a]
    simpa (discharger := decide) only [BitVec.add_zero,reg_set_other] using atRecord
  have permission : d.mem.canRead (record initial) 8 = true := by rw [show d.mem = u.mem from rfl,mem]; exact entry.sizeReadable
  obtain ⟨re,ce⟩ := load64 cd (j := 42) 10 1 0#64 rfl rfl (by unfold writable; decide) _ pointer permission
  let e := set d 10 (d.mem.read64 (record initial)) (sitePC base 42)
  refine ⟨e,ra.trans (rb.trans (rc.trans (rd.trans re))),ce,rfl,?_,?_,?_,?_,?_,?_⟩
  · dsimp only [e,d]
    simp (discharger := decide) only [reg_set_other,reg_set_same]
    rfl
  · dsimp only [e,d,c,b,a]
    simp (discharger := decide) only [reg_set_other]
  · dsimp only [e,d,c,b,a]
    simp (discharger := decide) only [reg_set_other]
  · dsimp only [e,d,c,b,a]
    simp (discharger := decide) only [reg_set_other]
  · dsimp only [e,d,c,b,a]
    simp (discharger := decide) only [reg_set_same,reg_set_other,amount]
    exact size_calc _ (body_bound entry)
  · dsimp only [e]
    rw [reg_set_same _ _ _ _ (by decide),show d.mem = u.mem from rfl,mem]

private theorem capacity_checks {initial u : State} (start : Cursor initial.pc 42 u)
    (wanted : reg u 9 = BitVec.ofNat 64 (3 * bodyCount initial / 4))
    (available : reg u 10 = size initial)
    (bound : bodyCount initial < 2^62) :
    ∃ t, Retires initial.pc u (plainTrace initial.pc [168,172] ++
        if (size initial).toNat < 24 then [] else plainTrace initial.pc [176,180]) t ∧
      Cursor initial.pc (if room initial then 46 else 84) t ∧
      t.mem = u.mem ∧ reg t 0 = reg u 0 ∧ reg t 1 = reg u 1 ∧ reg t 2 = reg u 2 ∧ reg t 3 = reg u 3 := by
  let base := initial.pc
  let a := (set u 10 (reg u 10 - 24#64) (sitePC base 43)).setPState
      (AddWithCarry64 (reg u 10) (~~~(24#64)) true).2
  obtain ⟨ra,ca⟩ := step42 start
  have carry : ConditionHolds .CC a.pstate = decide ((size initial).toNat < 24) := by
    change ConditionHolds .CC (AddWithCarry64 (reg u 10) (~~~(24#64)) true).2 = _
    rw [compare_cc64,available]
    rfl
  by_cases small : (size initial).toNat < 24
  · have take : ConditionHolds .CC a.pstate = true := by rw [carry,decide_eq_true small]
    obtain ⟨rb,cb⟩ := branch ca 84 44 .CC 164 rfl rfl rfl true take
    have lacks : ¬room initial := by unfold room; omega
    refine ⟨a.setPC (sitePC base 84),?_,?_,rfl,?_,?_,?_,?_⟩
    · simpa only [plainTrace,List.map_cons,List.map_nil,if_pos small,List.append_nil] using ra.trans rb
    · rw [if_neg lacks]
      exact cb
    all_goals
      dsimp only [a]
      simp (discharger := decide) only [reg_flags,reg_pc,reg_set_other]
  have take : ConditionHolds .CC a.pstate = false := by rw [carry,decide_eq_false small]
  let b := a.setPC (sitePC base 44)
  obtain ⟨rb,cb⟩ := branch ca 84 44 .CC 164 rfl rfl rfl false take
  let c := (b.setPState (AddWithCarry64 (reg b 10) (~~~(reg b 9)) true).2).setPC (sitePC base 45)
  obtain ⟨rc,cc⟩ := step_44 cb
  have condition : ConditionHolds .CC c.pstate = decide (¬room initial) := by
    change ConditionHolds .CC (AddWithCarry64 (reg b 10) (~~~(reg b 9)) true).2 = _
    dsimp only [b,a]
    simp (discharger := decide) only [reg_pc,reg_flags,reg_set_same,reg_set_other,wanted,available,compare_cc64,BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 3 * bodyCount initial / 4 < 2^64 by omega)]
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using room_case (s:=initial) (Nat.le_of_not_gt small))
  by_cases enough : room initial
  · have take : ConditionHolds .CC c.pstate = false := by rw [condition]; simp [enough]
    obtain ⟨rd,cd⟩ := branch cc 84 46 .CC 156 rfl rfl rfl false take
    refine ⟨c.setPC (sitePC base 46),?_,?_,rfl,?_,?_,?_,?_⟩
    · simpa only [plainTrace,List.map_cons,List.map_nil,if_neg small] using ra.trans (rb.trans (rc.trans rd))
    · rw [if_pos enough]
      exact cd
    all_goals
      dsimp only [c,b,a]
      simp (discharger := decide) only [reg_flags,reg_pc,reg_set_other]
  · have take : ConditionHolds .CC c.pstate = true := by rw [condition,decide_eq_true enough]
    obtain ⟨rd,cd⟩ := branch cc 84 46 .CC 156 rfl rfl rfl true take
    refine ⟨c.setPC (sitePC base 84),?_,?_,rfl,?_,?_,?_,?_⟩
    · simpa only [plainTrace,List.map_cons,List.map_nil,if_neg small] using ra.trans (rb.trans (rc.trans rd))
    · rw [if_neg enough]
      exact cd
    all_goals
      dsimp only [c,b,a]
      simp (discharger := decide) only [reg_flags,reg_pc,reg_set_other]

theorem check_capacity {initial u : State} (entry : Entry initial) (start : Cursor initial.pc 37 u)
    (mem : u.mem = initial.mem) (atRecord : reg u 1 = record initial)
    (atBody : reg u 2 = bodyStart initial) (amount : reg u 3 = BitVec.ofNat 64 (bodyCount initial)) :
    ∃ t, Retires initial.pc u (capacityTrace initial) t ∧
      Cursor initial.pc (if room initial then 50 else 84) t ∧ t.mem = initial.mem ∧
      reg t 0 = (if room initial then 5 else 1) ∧ reg t 1 = record initial ∧
      reg t 2 = bodyStart initial ∧ reg t 3 = BitVec.ofNat 64 (bodyCount initial) ∧
      (room initial → reg t 4 = record initial + 24#64 ∧ reg t 5 = 0#64 ∧ reg t 6 = 0#64) := by
  obtain ⟨v,rv,cv,vm,v0,v1,v2,v3,v9,v10⟩ := prepare_capacity entry start mem atRecord amount
  obtain ⟨w,rw0,cw,wm,w0,w1,w2,w3⟩ := capacity_checks cv v9 v10 (body_bound entry)
  by_cases enough : room initial
  case neg =>
    have fail : Cursor initial.pc 84 w := by rwa [if_neg enough] at cw
    refine ⟨w,?_,?_,wm.trans (vm.trans mem),?_, w1.trans (v1.trans atRecord),w2.trans (v2.trans atBody),
      w3.trans (v3.trans amount),fun h => (enough h).elim⟩
    · by_cases small : (size initial).toNat < 24 <;>
        simpa only [capacityTrace, if_pos, if_neg, small, enough, List.append_assoc,List.append_nil] using rv.trans rw0
    · rw [if_neg enough]
      exact fail
    · rw [if_neg enough]
      exact w0.trans v0
  rw [if_pos enough] at cw
  have enoughSize : ¬(size initial).toNat < 24 := by unfold room at enough; omega
  let base := initial.pc
  let a := set w 0 5 (sitePC base 47)
  obtain ⟨ra,ca⟩ := step_46 cw
  let b := set a 4 (reg a 1 + 24#64) (sitePC base 48)
  obtain ⟨rb,cb⟩ := step_47 ca
  let c := set b 5 0 (sitePC base 49)
  obtain ⟨rc,cc⟩ := step_48 cb
  let d := set c 6 0 (sitePC base 50)
  obtain ⟨rd,cd⟩ := step_49 cc
  refine ⟨d,?_,?_,wm.trans (vm.trans mem),?_,?_,?_,?_,?_⟩
  · simpa only [capacityTrace,if_neg enoughSize,if_pos enough,plainTrace,List.map_cons,List.map_nil,List.append_assoc]
      using rv.trans (rw0.trans (ra.trans (rb.trans (rc.trans rd))))
  · rw [if_pos enough]
    exact cd
  · rw [if_pos enough]
    dsimp only [d,c,b,a]
    simp (discharger := decide) only [reg_set_same,reg_set_other]
  · dsimp only [d,c,b,a]
    simpa (discharger := decide) only [reg_set_other] using w1.trans (v1.trans atRecord)
  · dsimp only [d,c,b,a]
    simpa (discharger := decide) only [reg_set_other] using w2.trans (v2.trans atBody)
  · dsimp only [d,c,b,a]
    simpa (discharger := decide) only [reg_set_other] using w3.trans (v3.trans amount)
  · intro _
    dsimp only [d,c,b,a]
    simp (discharger := decide) only [reg_set_same,reg_set_other,w1,v1,atRecord]
    exact ⟨trivial,rfl,rfl⟩

end Discv5.ENRTextDecode.ARM64
