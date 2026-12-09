import Proofs.Discv5IPFitsX86_64AdvanceGrants

namespace Discv5.IPFits.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

theorem scratch_increment_grant {g : Grants} {initial : Cpu} (entry : Entry g initial) (site : Site)
    (off : Nat) (fits : off + 8 ≤ 40) :
    Granted g initial ⟨sitePC initial.rip site, (instructionAt site).len,
      some (scratchWord initial (BitVec.ofNat 64 off), 8),
      some (scratchWord initial (BitVec.ofNat 64 off), 8)⟩ := by
  have span : Span (stack initial) (scratchWord initial (BitVec.ofNat 64 off)) 8 := by
    intro j fit
    exact workInside (workWord (off := off) entry fits j fit)
  refine ⟨caller_code_grant entry site, ?_, ?_⟩
  · intro p width same
    simp only [Option.some.injEq, Prod.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same.symm
    exact read_grant entry (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl span)))))
  · intro p width same
    simp only [Option.some.injEq, Prod.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same.symm
    exact write_grant entry span

theorem increment_table_granted {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 52 s) {i : Nat} {counts : Counts} (args : LoopArgs initial s i counts) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧ Cursor initial 53 t ∧
      LoopArgs initial t i (counts.1 + 1, counts.2) ∧ t.flags.df = s.flags.df ∧ trace.length = 1 ∧
      ∀ event ∈ trace, Granted g initial event := by
  obtain ⟨t, trace, run, next, argsT, df, length⟩ := increment_table entry cursor args
  obtain ⟨candidate, _⟩ := increment_scratch (j := 53) entry cursor 0 4 rfl rfl (by decide)
  have same := (run.same_length candidate (by simpa using length)).2
  refine ⟨t, trace, run, next, argsT, df, length, ?_⟩
  rw [same]
  intro event member
  simp only [List.mem_singleton] at member
  subst event
  exact scratch_increment_grant entry 52 0 (by decide)

theorem increment_bucket_granted {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 56 s) {i : Nat} {counts : Counts} (args : LoopArgs initial s i counts) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧ Cursor initial 57 t ∧
      LoopArgs initial t i (counts.1, counts.2 + 1) ∧ t.flags.df = s.flags.df ∧ trace.length = 1 ∧
      ∀ event ∈ trace, Granted g initial event := by
  obtain ⟨t, trace, run, next, argsT, df, length⟩ := increment_bucket entry cursor args
  obtain ⟨candidate, _⟩ := increment_scratch (j := 57) entry cursor 8 5 rfl rfl (by decide)
  have same := (run.same_length candidate (by simpa using length)).2
  refine ⟨t, trace, run, next, argsT, df, length, ?_⟩
  rw [same]
  intro event member
  simp only [List.mem_singleton] at member
  subst event
  exact scratch_increment_grant entry 56 8 (by decide)

theorem test_bucket_granted {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 53 s) {i : Nat} {counts : Counts} (listed : i < slots)
    (args : LoopArgs initial s i counts) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧
      Cursor initial (if ((slot initial i).bucket.zeroExtend 64 == initial.regs.rdx) then 56 else 57) t ∧
      LoopArgs initial t i counts ∧ t.flags.df = s.flags.df ∧ trace.length = 3 ∧ ∀ event ∈ trace, Granted g initial event := by
  let address := slotBase initial i + 0x69#64
  let value := (s.mem.read address).zeroExtend 64
  let loaded : Cpu := {s with regs := s.regs.set .rax value, rip := sitePC initial.rip 54}
  have located : ({base := some .r13, disp := 0x69} : Ea).addr s (s.rip + 5#64) = address := by
    change s.regs.r13 + 0#64 + 0x69#64 = _
    rw [BitVec.add_zero, args.pointer]
  have effect : step (instructionAt 53) s = loaded := by
    rw [show instructionAt 53 = ⟨.movx .zero .d .b .rax (.mem {base := some .r13, disp := 0x69}), 5⟩ from rfl,
      step_movx_memsrc .zero .d .b _ _ cursor.live rfl, located, cursor.here, next_pc _ 53 54 5 (by decide)]
    have mask (v : BitVec 8) : (v.setWidth 64 &&& 255#64 &&& 4294967295#64) = v.setWidth 64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.toNat_setWidth]
      have small := v.isLt
      have bound : v.toNat < 2^64 := by omega
      rw [Nat.mod_eq_of_lt bound]
      change (v.toNat &&& (2^8 - 1)) &&& (2^32 - 1) = v.toNat
      rw [Nat.and_two_pow_sub_one_of_lt_two_pow small,
        Nat.and_two_pow_sub_one_of_lt_two_pow (by omega : v.toNat < 2^32)]
    simp [loaded, value, Cpu.readMem, Mem.readSize, Mem.readN, Size.bytes, Value.zext,
      Value.trunc, Value.writeView, Size.mask, mask]
  have ran := cursor.retireAt entry effect
  have c54 : Cursor initial 54 loaded := cursor.keep rfl rfl rfl rfl
  let compared := (loaded.setFlags (Flags.sub .q loaded.regs.rax loaded.regs.rbp loaded.flags)).setRip (sitePC initial.rip 55)
  have cmp : step (instructionAt 54) loaded = compared := by
    rw [show instructionAt 54 = ⟨.bin .cmp .q (.reg .rax) (.reg .rbp), 3⟩ from rfl,
      step_cmp_reg_reg .q .rax .rbp c54.live, c54.here, next_pc _ 54 55 3 (by decide)]
    have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
    simp [compared, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Regs.get, Value.trunc, Size.mask, full]
  have ranCmp := c54.retireAt entry cmp
  have c55 : Cursor initial 55 compared := c54.keep rfl rfl rfl rfl
  have same := slot_byte entry cursor.memory (i := i) (off := 105) listed (by decide)
  have tested : Cc.ne.eval compared.flags = !((slot initial i).bucket.zeroExtend 64 == initial.regs.rdx) := by
    change (!(Flags.sub .q loaded.regs.rax loaded.regs.rbp loaded.flags).zf) = _
    rw [Discv5.IPLAN.X86_64.sub_zf_q]
    simp only [loaded, Regs.set, value]
    rw [args.args.bucket]
    change _ = !((initial.mem.read address).zeroExtend 64 == initial.regs.rdx)
    rw [same]
  let equal := (slot initial i).bucket.zeroExtend 64 == initial.regs.rdx
  obtain ⟨jump, next⟩ := c55.branchAt (yes := 57) (no := 56) entry .ne 2 5 (!equal) tested rfl rfl rfl
  have next' : Cursor initial (if equal then 56 else 57)
      (compared.setRip (sitePC initial.rip (if !equal then 57 else 56))) := by
    cases h : equal <;> simpa [h] using next
  refine ⟨_, _, ran.append (ranCmp.append jump), next', ?_, rfl, by simp, ?_⟩
  · exact args.preserve rfl rfl rfl rfl rfl rfl
  · have readGrant : Granted g initial (observe s (instructionAt 53)) := by
      change Granted g initial ⟨s.rip, 5, some (({base := some .r13, disp := 0x69} : Ea).addr s (s.rip + 5#64), 1), none⟩
      rw [located, cursor.here]
      exact slot_event_grant entry 53 listed (by decide : 105 + 1 ≤ stride)
    have compareGrant : Granted g initial (observe loaded (instructionAt 54)) := by
      change Granted g initial ⟨loaded.rip, 3, none, none⟩
      exact no_data_grant entry 54
    intro event member
    simp only [List.mem_append, List.mem_singleton] at member
    rcases member with h | h | h
    · exact h ▸ readGrant
    · exact h ▸ compareGrant
    · exact h ▸ no_data_grant entry 55

theorem count_matching_slot_granted {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 52 s) {i : Nat} {counts : Counts} (listed : i < slots)
    (args : LoopArgs initial s i counts) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧ Cursor initial 57 t ∧
      LoopArgs initial t i (counts.1 + 1,
        counts.2 + if (slot initial i).bucket.zeroExtend 64 == initial.regs.rdx then 1 else 0) ∧
      t.flags.df = s.flags.df ∧ trace.length ≤ 5 ∧ ∀ event ∈ trace, Granted g initial event := by
  obtain ⟨a, first, ran, c53, argsA, dfA, lenA, grantA⟩ := increment_table_granted entry cursor args
  obtain ⟨b, test, ranTest, gate, argsB, dfB, lenB, grantB⟩ := test_bucket_granted entry c53 listed argsA
  cases h : ((slot initial i).bucket.zeroExtend 64 == initial.regs.rdx) with
  | false =>
    have c57 : Cursor initial 57 b := by simpa [h] using gate
    refine ⟨b, first ++ test, ran.append ranTest, c57, ?_, dfB.trans dfA, ?_, ?_⟩
    · simpa [h] using argsB
    · simp [lenA, lenB]
    · intro event member
      rcases List.mem_append.mp member with h | h
      · exact grantA event h
      · exact grantB event h
  | true =>
    have c56 : Cursor initial 56 b := by simpa [h] using gate
    obtain ⟨c, last, ranLast, c57, argsC, dfC, lenC, grantC⟩ := increment_bucket_granted entry c56 argsB
    refine ⟨c, first ++ test ++ last, (ran.append ranTest).append ranLast, c57, ?_, dfC.trans (dfB.trans dfA), ?_, ?_⟩
    · simpa [h] using argsC
    · simp [lenA, lenB, lenC]
    · intro event member
      simp only [List.mem_append, or_assoc] at member
      rcases member with h | h | h
      · exact grantA event h
      · exact grantB event h
      · exact grantC event h

end Discv5.IPFits.X86_64
