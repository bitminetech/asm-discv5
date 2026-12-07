import Proofs.Discv5ENRTextDecodeX86_64Validate

set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false

namespace Discv5.ENRTextDecode.X86_64

open X86 Discv5.Baseline

private theorem test_zero (s : Cpu) (r : GPR) (mask ip : Address)
    (bound : mask.toNat < 2^32) :
    Cc.eval .e (tested s r mask ip).flags = decide ((s.regs.get r &&& mask) = 0) := by
  have wide : Value.trunc .d mask = mask := by
    apply BitVec.eq_of_toNat_eq
    change mask.toNat &&& (2^32-1) = mask.toNat
    exact Nat.and_two_pow_sub_one_of_lt_two_pow bound
  change (Value.trunc .d (Value.trunc .d (Value.trunc .d (s.regs.get r) &&& Value.trunc .d mask)) == 0#64) = _
  rw [wide]
  have retained : Value.trunc .d (Value.trunc .d (s.regs.get r) &&& mask) = s.regs.get r &&& mask := by
    change ((s.regs.get r &&& 4294967295#64) &&& mask) &&& 4294967295#64 = _
    have full : 4294967295#64 &&& mask = mask := by
      rw [BitVec.and_comm]
      exact wide
    calc
      _ = (s.regs.get r &&& mask) &&& (4294967295#64 &&& 4294967295#64) := by ac_rfl
      _ = s.regs.get r &&& mask := by
        rw [BitVec.and_self, BitVec.and_assoc]
        exact congrArg (s.regs.get r &&& ·) wide
  rw [retained]
  have keep : Value.trunc .d (s.regs.get r &&& mask) = s.regs.get r &&& mask := by
    change (s.regs.get r &&& mask) &&& 4294967295#64 = _
    rw [BitVec.and_assoc]
    exact congrArg (s.regs.get r &&& ·) wide
  rw [keep]
  exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, decide_eq_true_eq]; exact Iff.rfl)

theorem pad_dispatch {s u : Cpu} (entry : Entry s) (start : Cursor s.rip 41 u) :
    let t := advance u (sitePC s.rip 97)
    Retires s.rip u [plain s.rip 139 5] t ∧ Cursor s.rip 97 t := by
  exact jmp start 185 5 rfl (relative_target start 5 185 (next := 97) rfl) (siteCanonical entry 97)

private def finalAddress (s : Cpu) : Address := s.regs.rbx + (s.regs.r12 - 1#64)

theorem load_final {base : Address} {s : Cpu} (start : Cursor base 99 s) :
    let t := update s .rdx ((s.mem.read (finalAddress s)).zeroExtend 64) (sitePC base 100)
    Retires base s [reading base 338 6 (finalAddress s) 1] t ∧ Cursor base 100 t := by
  let ea : Ea := {base := some .rbx, index := some .r12, scale := .s1, disp := -1}
  have pc := rip_advance start (next := 100) rfl
  have addr : ea.addr s (sitePC base 100) = finalAddress s := by
    change s.regs.rbx + s.regs.r12 * 1#64 + (-1#64) = _
    rw [BitVec.mul_one, BitVec.add_assoc, ← BitVec.sub_eq_add_neg]
    rfl
  have step := loadByte start .rdx ea 6 _ rfl rfl pc addr rfl
  rw [loadByteValue] at step
  exact step

def padRank (byte : BitVec 8) : Address :=
  if upper byte then Value.trunc .d (byte.zeroExtend 64 - 65#64)
  else if 97 ≤ byte.toNat then Value.trunc .d (byte.zeroExtend 64 - 71#64)
  else Value.trunc .d (byte.zeroExtend 64 + 4#64)

def padReject (byte : BitVec 8) : Prop :=
  ¬upper byte ∧ byte.toNat < 97 ∧ 57 < byte.toNat

instance (byte : BitVec 8) : Decidable (padReject byte) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def padClassTrace (base : Address) (byte : BitVec 8) : List Access :=
  [plain base 344 4, plain base 348 4, plain base 352 2] ++
  (if upper byte then [] else [plain base 354 4, plain base 358 3, plain base 361 2] ++
    if 97 ≤ byte.toNat then [] else [plain base 363 4, plain base 367 3, plain base 370 2])

private theorem unsigned_byte (byte : BitVec 8) :
    Value.uval .d (Value.trunc .d (byte.zeroExtend 64)) = byte.toNat := by
  have bounded := byte.isLt
  simp [Value.uval, low32, BitVec.zeroExtend, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (show byte.toNat < 2^32 by omega),
    Nat.mod_eq_of_lt (show byte.toNat < 2^64 by omega)]

private theorem cmp_ae (byte : BitVec 8) (flags : Flags) :
    Cc.eval .ae (Flags.sub .d (Value.trunc .d (byte.zeroExtend 64)) (Value.trunc .d 97) flags)
      = decide (97 ≤ byte.toNat) := by
  change (!decide (Value.uval .d (Value.trunc .d (byte.zeroExtend 64)) < 97)) = _
  rw [unsigned_byte]
  by_cases h : 97 ≤ byte.toNat
  · simp [h, show ¬byte.toNat < 97 by omega]
  · simp [h, show byte.toNat < 97 by omega]

private theorem cmp_above (byte : BitVec 8) (flags : Flags) :
    Cc.eval .a (Flags.sub .d (Value.trunc .d (byte.zeroExtend 64)) (Value.trunc .d 57) flags)
      = decide (57 < byte.toNat) := by
  let f := Flags.sub .d (Value.trunc .d (byte.zeroExtend 64)) (Value.trunc .d 57) flags
  have less : f.cf = decide (byte.toNat < 57) := by
    change decide (Value.uval .d (Value.trunc .d (byte.zeroExtend 64)) < 57) = _
    rw [unsigned_byte]
  have equal : f.zf = decide (byte = 57#8) := compare_byte byte (57#8) flags
  change ((!f.cf) && !f.zf) = _
  rw [less, equal]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  have same : byte = 57#8 ↔ byte.toNat = 57 := BitVec.toNat_inj.symm
  rw [same]
  omega

private theorem pad_upper : RangeSite 100 101 102 109 103 65 26 18 := by
  constructor <;> decide +kernel

theorem classify_pad {s u : Cpu} (entry : Entry s) (start : Cursor s.rip 100 u)
    (byte : BitVec 8) (known : u.regs.rdx = byte.zeroExtend 64) :
    ∃ t, Retires s.rip u (padClassTrace s.rip byte) t ∧
      Cursor s.rip (if padReject byte then 89 else 109) t ∧ ClassFrame u t ∧
      (¬padReject byte → t.regs.r8 = padRank byte) := by
  obtain ⟨a, ra, ca, frameA, rankA⟩ := check_range entry start byte known 65 26
    (by decide) (by decide) 18 pad_upper
  have upperIff : (65 ≤ byte.toNat ∧ byte.toNat < 65 + 26) = upper byte := propext (by unfold upper; omega)
  have newCursor : Cursor s.rip (if upper byte then 109 else 103) a := by simpa only [upperIff] using ca
  clear ca
  by_cases upperCase : upper byte
  · have legal : ¬padReject byte := fun h => h.1 upperCase
    refine ⟨a, ?_, ?_, frameA, ?_⟩
    · simpa [padClassTrace, upperCase] using ra
    · simpa [legal, upperCase] using newCursor
    · intro _
      simpa only [padRank, if_pos upperCase] using rankA
  rw [if_neg upperCase] at newCursor
  let v := byte.zeroExtend 64 - 71#64
  let b := update a .r8 (Value.trunc .d v) (sitePC s.rip 104)
  have exactEA : Ea.offset {base := some .rdx, disp := -71} a (sitePC s.rip 104) = v := by
    simp [Ea.offset, Regs.get, frameA.byte, known, v, BitVec.sub_eq_add_neg]
  obtain ⟨rb, cb⟩ := lea newCursor .d .r8 _ 4 v rfl rfl (rip_advance newCursor (next := 104) rfl) exactEA rfl
  obtain ⟨rc, cc⟩ := compareImm cb .d .rdx 97 3 rfl (rip_advance cb (next := 105) rfl)
  let beforeJump := { (advance b (sitePC s.rip 105)) with
    flags := Flags.sub .d (b.getReg .d .rdx) (Value.trunc .d 97) b.flags }
  have byteB : b.regs.rdx = byte.zeroExtend 64 := frameA.byte.trans known
  have lowerFlag : Cc.eval .ae beforeJump.flags = decide (97 ≤ byte.toNat) := by
    change Cc.eval .ae (Flags.sub .d (Value.trunc .d b.regs.rdx) (Value.trunc .d 97) b.flags) = _
    rw [byteB]
    exact cmp_ae _ _
  have pre := ra.trans (rb.trans rc)
  have frameB : ClassFrame u beforeJump := frameA.trans ⟨rfl, rfl⟩
  by_cases lo : 97 ≤ byte.toNat
  · have flag : Cc.eval .ae beforeJump.flags = true := by rw [lowerFlag]; simp [lo]
    obtain ⟨rd, cd⟩ := branch cc .ae 9 2 rfl (relative_target cc 2 9 (next := 109) rfl)
      (rip_advance cc (next := 106) rfl) (siteCanonical entry 109) true flag
    have legal : ¬padReject byte := fun h => (Nat.not_lt_of_ge lo) h.2.1
    refine ⟨advance beforeJump (sitePC s.rip 109), ?_, ?_, frameB.trans ⟨rfl, rfl⟩, ?_⟩
    · simpa [padClassTrace, upperCase, lo] using pre.trans rd
    · simpa [legal] using cd
    · intro _
      simp [beforeJump, advance, b, update, v, padRank, upperCase, lo, Regs.set]
  have flag : Cc.eval .ae beforeJump.flags = false := by rw [lowerFlag]; simp [lo]
  obtain ⟨rd, cd⟩ := branch cc .ae 9 2 rfl (relative_target cc 2 9 (next := 109) rfl)
    (rip_advance cc (next := 106) rfl) (siteCanonical entry 109) false flag
  let d := advance beforeJump (sitePC s.rip 106)
  let plus := byte.zeroExtend 64 + 4#64
  let e := update d .r8 (Value.trunc .d plus) (sitePC s.rip 107)
  have exactPlus : Ea.offset {base := some .rdx, disp := 4} d (sitePC s.rip 107) = plus := by
    change d.regs.rdx + 0#64 + 4#64 = _
    simp [plus, show d.regs.rdx = byte.zeroExtend 64 from byteB]
  obtain ⟨re, ce⟩ := lea cd .d .r8 _ 4 plus rfl rfl (rip_advance cd (next := 107) rfl) exactPlus rfl
  obtain ⟨rf, cf⟩ := compareImm ce .d .rdx 57 3 rfl (rip_advance ce (next := 108) rfl)
  let f := { (advance e (sitePC s.rip 108)) with
    flags := Flags.sub .d (e.getReg .d .rdx) (Value.trunc .d 57) e.flags }
  have invalidFlag : Cc.eval .a f.flags = decide (padReject byte) := by
    change Cc.eval .a (Flags.sub .d (Value.trunc .d e.regs.rdx) (Value.trunc .d 57) e.flags) = _
    rw [show e.regs.rdx = byte.zeroExtend 64 from byteB, cmp_above]
    simp [padReject, upperCase, Nat.lt_of_not_ge lo]
  obtain ⟨rg, cg⟩ := branch cf .a (-58) 2 rfl (relative_target cf 2 (-58) (next := 89) rfl)
    (rip_advance cf (next := 109) rfl) (siteCanonical entry 89) (decide (padReject byte)) invalidFlag
  refine ⟨advance f (sitePC s.rip (if padReject byte then 89 else 109)), ?_, ?_,
    frameB.trans ⟨rfl,rfl⟩, ?_⟩
  · by_cases rejected : padReject byte <;>
      simpa [padClassTrace, upperCase, lo, rejected] using pre.trans (rd.trans (re.trans (rf.trans rg)))
  · by_cases rejected : padReject byte <;> simpa [rejected] using cg
  · intro _
    simp [advance, f, e, update, plus, padRank, upperCase, lo, Regs.set]


private theorem test_mod4 (v : Address) : v &&& 2#64 = 0#64 ↔ v.toNat % 4 < 2 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and]
  change (v.toNat &&& 2) = 0 ↔ v.toNat % 4 < 2
  have low : ((v.toNat % 4) &&& 2) = (v.toNat &&& 2) := by
    rw [← Nat.and_two_pow_sub_one_eq_mod v.toNat 2, Nat.and_assoc]
    rfl
  rw [← low]
  have casesMod : v.toNat % 4 = 0 ∨ v.toNat % 4 = 1 ∨ v.toNat % 4 = 2 ∨ v.toNat % 4 = 3 := by omega
  rcases casesMod with h | h | h | h <;> rw [h] <;> decide +kernel

private theorem test_mod2 (v : Address) : v &&& 1#64 = 0#64 ↔ v.toNat % 2 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and]
  change (v.toNat &&& 1) = 0 ↔ v.toNat % 2 = 0
  rw [Nat.and_comm, Nat.one_and_eq_mod_two]


def padMaskTrace (base : Address) (byte : BitVec 8) (even : Bool) : List Access :=
  [plain base 372 7, plain base 379 2] ++
    if even then
      [plain base 381 7, plain base 388 2] ++
        if padRank byte &&& 15#64 = 0#64 then [plain base 390 2] else []
    else [plain base 392 7, plain base 399 2]

private theorem branch_equal_test (s : Cpu) (r : GPR) (mask ip : Address)
    (bound : mask.toNat < 2^32) :
    Cc.eval .ne (tested s r mask ip).flags = decide ((s.regs.get r &&& mask) ≠ 0) := by
  change (!Cc.eval .e (tested s r mask ip).flags) = _
  rw [test_zero s r mask ip bound]
  by_cases ok : (s.regs.get r &&& mask) = 0 <;> simp [ok]

set_option maxHeartbeats 3000000 in
theorem check_mask {s u : Cpu} (entry : Entry s) (start : Cursor s.rip 109 u)
    (byte : BitVec 8) (rank : u.regs.r8 = padRank byte) :
    let even := u.regs.r12.toNat % 2 = 0
    let valid := (padRank byte &&& (if even then 15#64 else 3#64)) = 0#64
    ∃ t, Retires s.rip u (padMaskTrace s.rip byte (decide even)) t ∧
      Cursor s.rip (if valid then 116 else 89) t ∧ t.mem = u.mem ∧ t.regs = u.regs := by
  let a := tested u .r12 1 (sitePC s.rip 110)
  obtain ⟨ra, ca⟩ := testImm start .r12 1 7 rfl (rip_advance start (next := 110) rfl)
  have branchFlag : Cc.eval .ne a.flags = decide (u.regs.r12.toNat % 2 ≠ 0) := by
    change Cc.eval .ne (tested u .r12 1 (sitePC s.rip 110)).flags = _
    rw [branch_equal_test _ _ _ _ (by decide)]
    change decide ((u.regs.r12 &&& 1#64) ≠ 0#64) = _
    have h := test_mod2 u.regs.r12
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, ne_eq, h])
  by_cases even : u.regs.r12.toNat % 2 = 0
  · have pass : Cc.eval .ne a.flags = false := by rw [branchFlag]; simp [even]
    obtain ⟨rb, cb⟩ := branch ca .ne 11 2 rfl (relative_target ca 2 11 (next := 114) rfl)
      (rip_advance ca (next := 111) rfl) (siteCanonical entry 114) false pass
    let b := advance a (sitePC s.rip 111)
    let c := tested b .r8 15 (sitePC s.rip 112)
    obtain ⟨rc, cc⟩ := testImm cb .r8 15 7 rfl (rip_advance cb (next := 112) rfl)
    have cond : Cc.eval .ne c.flags = decide ((padRank byte &&& 15#64) ≠ 0#64) := by
      change Cc.eval .ne (tested b .r8 15 (sitePC s.rip 112)).flags = _
      rw [branch_equal_test _ _ _ _ (by decide)]
      change decide ((u.regs.r8 &&& 15#64) ≠ 0#64) = _
      rw [rank]
    have pre := ra.trans (rb.trans rc)
    by_cases valid : (padRank byte &&& 15#64) = 0#64
    · obtain ⟨rd, cd⟩ := branch cc .ne (-76) 2 rfl (relative_target cc 2 (-76) (next := 89) rfl)
        (rip_advance cc (next := 113) rfl) (siteCanonical entry 89) false (by change Cc.eval .ne c.flags = _; rw [cond]; simp [valid])
      obtain ⟨re, ce⟩ := jmp cd 9 2 rfl (relative_target cd 2 9 (next := 116) rfl) (siteCanonical entry 116)
      refine ⟨advance (advance c (sitePC s.rip 113)) (sitePC s.rip 116), ?_, ?_, rfl, rfl⟩
      · simpa [padMaskTrace, even, valid] using pre.trans (rd.trans re)
      · simpa [even, valid] using ce
    · obtain ⟨rd, cd⟩ := branch cc .ne (-76) 2 rfl (relative_target cc 2 (-76) (next := 89) rfl)
        (rip_advance cc (next := 113) rfl) (siteCanonical entry 89) true (by change Cc.eval .ne c.flags = _; rw [cond]; simp [valid])
      refine ⟨advance c (sitePC s.rip 89), ?_, ?_, rfl, rfl⟩
      · simpa [padMaskTrace, even, valid] using pre.trans rd
      · simpa [even, valid] using cd
  · have pass : Cc.eval .ne a.flags = true := by rw [branchFlag]; simp [even]
    obtain ⟨rb, cb⟩ := branch ca .ne 11 2 rfl (relative_target ca 2 11 (next := 114) rfl)
      (rip_advance ca (next := 111) rfl) (siteCanonical entry 114) true pass
    let b := advance a (sitePC s.rip 114)
    let c := tested b .r8 3 (sitePC s.rip 115)
    obtain ⟨rc, cc⟩ := testImm cb .r8 3 7 rfl (rip_advance cb (next := 115) rfl)
    have cond : Cc.eval .ne c.flags = decide ((padRank byte &&& 3#64) ≠ 0#64) := by
      change Cc.eval .ne (tested b .r8 3 (sitePC s.rip 115)).flags = _
      rw [branch_equal_test _ _ _ _ (by decide)]
      change decide ((u.regs.r8 &&& 3#64) ≠ 0#64) = _
      rw [rank]
    obtain ⟨rd, cd⟩ := branch cc .ne (-87) 2 rfl (relative_target cc 2 (-87) (next := 89) rfl)
      (rip_advance cc (next := 116) rfl) (siteCanonical entry 89) _ cond
    refine ⟨advance c (sitePC s.rip (if decide ((padRank byte &&& 3#64) ≠ 0#64) then 89 else 116)),
      ?_, ?_, rfl, rfl⟩
    · simpa [padMaskTrace, even] using ra.trans (rb.trans (rc.trans rd))
    · by_cases valid : (padRank byte &&& 3#64) = 0#64 <;> simpa [even, valid] using cd

def tailAddress (src : Address) (len : Nat) : Address := src + BitVec.ofNat 64 (len - 1)

def padAllows (m : Mem) (src : Address) (len : Nat) : Prop :=
  if len % 4 < 2 then True else
    let byte := m.read (tailAddress src len)
    ¬padReject byte ∧ (padRank byte &&& (if len % 2 = 0 then 15#64 else 3#64)) = 0#64

instance (m : Mem) (src : Address) (len : Nat) : Decidable (padAllows m src len) := by
  unfold padAllows
  split <;> infer_instance

def padTrace (base : Address) (m : Mem) (src : Address) (len : Nat) : List Access :=
  [plain base 139 5, plain base 329 7, plain base 336 2] ++
    if len % 4 < 2 then [] else
      let ptr := tailAddress src len
      let byte := m.read ptr
      [reading base 338 6 ptr 1] ++ padClassTrace base byte ++
        if padReject byte then [] else padMaskTrace base byte (decide (len % 2 = 0))

private theorem ClassFrame.validation {s t : Cpu} (frame : ClassFrame s t) : ValidationFrame s t := by
  refine ⟨frame.memory, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [frame.registers] <;> rfl

set_option maxHeartbeats 3000000 in
theorem pad_replay {s u : Cpu} (entry : Entry s) (start : Cursor s.rip 41 u)
    (src : Address) (len : Nat) (atInput : u.regs.rbx = src) (count : u.regs.r12.toNat = len) :
    ∃ t, Retires s.rip u (padTrace s.rip u.mem src len) t ∧
      Cursor s.rip (if padAllows u.mem src len then 116 else 89) t ∧ ValidationFrame u t := by
  let a := advance u (sitePC s.rip 97)
  obtain ⟨ra, ca⟩ := pad_dispatch entry start
  let b := tested a .r12 2 (sitePC s.rip 98)
  obtain ⟨rb, cb⟩ := testImm ca .r12 2 7 rfl (rip_advance ca (next := 98) rfl)
  have isFull : Cc.eval .e b.flags = decide (len % 4 < 2) := by
    change Cc.eval .e (tested a .r12 2 (sitePC s.rip 98)).flags = _
    rw [test_zero _ _ _ _ (by decide)]
    change decide (u.regs.r12 &&& 2#64 = 0#64) = _
    have h := test_mod4 u.regs.r12
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, h, count])
  by_cases full : len % 4 < 2
  · have flag : Cc.eval .e b.flags = true := by rw [isFull]; simp [full]
    obtain ⟨rc, cc⟩ := branch cb .e 63 2 rfl (relative_target cb 2 63 (next := 116) rfl)
      (rip_advance cb (next := 99) rfl) (siteCanonical entry 116) true flag
    refine ⟨advance b (sitePC s.rip 116), ?_, ?_, ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
    · simpa [padTrace, full] using ra.trans (rb.trans rc)
    · simpa [padAllows, full] using cc
  have flag : Cc.eval .e b.flags = false := by rw [isFull]; simp [full]
  obtain ⟨rc, cc⟩ := branch cb .e 63 2 rfl (relative_target cb 2 63 (next := 116) rfl)
    (rip_advance cb (next := 99) rfl) (siteCanonical entry 116) false flag
  let c := advance b (sitePC s.rip 99)
  have loc : finalAddress c = tailAddress src len := by
    change u.regs.rbx + (u.regs.r12 - 1#64) = _
    rw [atInput]
    unfold tailAddress
    have shift : u.regs.r12 - 1#64 = BitVec.ofNat 64 (len - 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by change 1 ≤ u.regs.r12.toNat; omega), count, BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (show len - 1 < 2^64 by have := u.regs.r12.isLt; omega)).symm
    rw [shift]
  obtain ⟨rd, cd⟩ := load_final cc
  let byte := u.mem.read (tailAddress src len)
  let d := update c .rdx (byte.zeroExtend 64) (sitePC s.rip 100)
  change Retires s.rip c [reading s.rip 338 6 (finalAddress c) 1]
    (update c ((.rdx : GPR)) ((c.mem.read (finalAddress c)).zeroExtend 64) (sitePC s.rip 100)) at rd
  change Cursor s.rip 100
    (update c ((.rdx : GPR)) ((c.mem.read (finalAddress c)).zeroExtend 64) (sitePC s.rip 100)) at cd
  rw [loc] at rd cd
  change Cursor s.rip 100 d at cd
  obtain ⟨e, re, ce, frame, value⟩ := classify_pad entry cd byte (by rfl)
  have framed : ValidationFrame u e := (show ValidationFrame u d from ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩).trans
    frame.validation
  have pre := ra.trans (rb.trans (rc.trans (rd.trans re)))
  by_cases bad : padReject byte
  · refine ⟨e, ?_, ?_, framed⟩
    · simpa [padTrace, full, byte, bad, c, b, a, advance, tested, List.append_assoc] using pre
    · simpa [padAllows, full, byte, bad] using ce
  rw [if_neg bad] at ce
  obtain ⟨t, rt, ct, mem, regs⟩ := check_mask entry ce byte (value bad)
  have lenE : e.regs.r12.toNat = len := (congrArg BitVec.toNat framed.r12).trans count
  have frameT : ValidationFrame e t := by
    refine ⟨mem,?_,?_,?_,?_,?_⟩ <;> rw [regs]
  refine ⟨t, ?_, ?_, framed.trans frameT⟩
  · simpa [padTrace, full, byte, bad, lenE, c, b, a, advance, tested, List.append_assoc] using pre.trans rt
  · simpa [padAllows, full, byte, bad, lenE] using ct

theorem pad_rank_correct (byte : BitVec 8) (v : BitVec 6) (parsed : alphabet byte = some v)
    (even : Bool) :
    (¬padReject byte ∧ (padRank byte &&& (if even then 15#64 else 3#64)) = 0#64) ↔
      v.toNat % (if even then 16 else 4) = 0 := by
  have checked : ∀ (byte : BitVec 8) (even : Bool),
      (match alphabet byte with
      | none => true
      | some v =>
        decide (¬padReject byte ∧ (padRank byte &&& (if even then 15#64 else 3#64)) = 0#64) ==
          decide (v.toNat % (if even then 16 else 4) = 0)) = true := by decide +kernel
  have valid := checked byte even
  rw [parsed] at valid
  have result : decide (¬padReject byte ∧ (padRank byte &&& (if even then 15#64 else 3#64)) = 0#64) =
      decide (v.toNat % (if even then 16 else 4) = 0) := by simpa only [beq_iff_eq] using valid
  exact ⟨fun h => of_decide_eq_true (result.symm.trans (decide_eq_true h)),
    fun h => of_decide_eq_true (result.trans (decide_eq_true h))⟩


end Discv5.ENRTextDecode.X86_64
