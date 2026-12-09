import Proofs.Discv5IPFitsX86_64PublicSlot

namespace Discv5.IPFits.X86_64
open X86
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

def tableCountObservation (initial : Cpu) : List Access :=
  [⟨sitePC initial.rip 52, 4, some (scratchWord initial 0, 8), some (scratchWord initial 0, 8)⟩]

def bucketCountObservation (initial : Cpu) : List Access :=
  [⟨sitePC initial.rip 56, 5, some (scratchWord initial 8, 8), some (scratchWord initial 8, 8)⟩]

theorem increment_table_exact {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 52 s) {i : Nat} {counts : Counts} (args : LoopArgs initial s i counts) :
    ∃ t, Replay initial.rip (returnPC initial) s (tableCountObservation initial) t ∧ Cursor initial 53 t ∧
      LoopArgs initial t i (counts.1 + 1, counts.2) ∧ t.flags.df = s.flags.df := by
  obtain ⟨t, trace, run, next, argsT, df, length⟩ := increment_table entry cursor args
  obtain ⟨candidate, _⟩ := increment_scratch (j := 53) entry cursor 0 4 rfl rfl (by decide)
  have same := (run.same_length candidate (by simpa using length)).2
  rw [same] at run
  exact ⟨t, by simpa [tableCountObservation] using run, next, argsT, df⟩

theorem increment_bucket_exact {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 56 s) {i : Nat} {counts : Counts} (args : LoopArgs initial s i counts) :
    ∃ t, Replay initial.rip (returnPC initial) s (bucketCountObservation initial) t ∧ Cursor initial 57 t ∧
      LoopArgs initial t i (counts.1, counts.2 + 1) ∧ t.flags.df = s.flags.df := by
  obtain ⟨t, trace, run, next, argsT, df, length⟩ := increment_bucket entry cursor args
  obtain ⟨candidate, _⟩ := increment_scratch (j := 57) entry cursor 8 5 rfl rfl (by decide)
  have same := (run.same_length candidate (by simpa using length)).2
  rw [same] at run
  exact ⟨t, by simpa [bucketCountObservation] using run, next, argsT, df⟩

def bucketTestObservations (initial : Cpu) (i : Nat) : List Access :=
  [⟨sitePC initial.rip 53, 5, some (slotBase initial i + 0x69#64, 1), none⟩,
   ⟨sitePC initial.rip 54, 3, none, none⟩, ⟨sitePC initial.rip 55, 2, none, none⟩]

theorem test_bucket_exact {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 53 s) {i : Nat} {counts : Counts} (listed : i < slots)
    (args : LoopArgs initial s i counts) :
    ∃ t, Replay initial.rip (returnPC initial) s (bucketTestObservations initial i) t ∧
      Cursor initial (if ((slot initial i).bucket.zeroExtend 64 == initial.regs.rdx) then 56 else 57) t ∧
      LoopArgs initial t i counts ∧ t.flags.df = s.flags.df := by
  obtain ⟨t, trace, run, next, argsT, df, length⟩ := test_bucket entry cursor listed args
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
  obtain ⟨jump, _⟩ := c55.branchAt (yes := 57) (no := 56) entry .ne 2 5
    (Cc.ne.eval compared.flags) rfl rfl rfl rfl
  have ev0 : observe s (instructionAt 53) = ⟨sitePC initial.rip 53, 5, some (address, 1), none⟩ := by
    change (⟨s.rip, 5, some (({base := some .r13, disp := 0x69} : Ea).addr s (s.rip + 5#64), 1), none⟩ : Access) = _
    rw [located, cursor.here]
  have ev1 : observe loaded (instructionAt 54) = ⟨sitePC initial.rip 54, 3, none, none⟩ := rfl
  rw [ev0] at ran
  rw [ev1] at ranCmp
  have candidate := ran.append (ranCmp.append jump)
  have same := (run.same_length candidate (by simpa using length)).2
  rw [same] at run
  exact ⟨t, by simpa [bucketTestObservations, address] using run, next, argsT, df⟩

def countObservations (initial : Cpu) (i : Nat) : List Access :=
  tableCountObservation initial ++ bucketTestObservations initial i ++
    if (slot initial i).bucket.zeroExtend 64 == initial.regs.rdx then bucketCountObservation initial else []

theorem count_matching_slot_exact {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 52 s) {i : Nat} {counts : Counts} (listed : i < slots)
    (args : LoopArgs initial s i counts) :
    ∃ t, Replay initial.rip (returnPC initial) s (countObservations initial i) t ∧ Cursor initial 57 t ∧
      LoopArgs initial t i (counts.1 + 1,
        counts.2 + if (slot initial i).bucket.zeroExtend 64 == initial.regs.rdx then 1 else 0) ∧
      t.flags.df = s.flags.df := by
  obtain ⟨a, first, c53, argsA, dfA⟩ := increment_table_exact entry cursor args
  obtain ⟨b, test, gate, argsB, dfB⟩ := test_bucket_exact entry c53 listed argsA
  cases h : ((slot initial i).bucket.zeroExtend 64 == initial.regs.rdx) with
  | false =>
    have c57 : Cursor initial 57 b := by simpa [h] using gate
    refine ⟨b, ?_, c57, ?_, dfB.trans dfA⟩
    · simpa only [countObservations, h, if_false, List.append_nil] using first.append test
    · simpa [h] using argsB
  | true =>
    have c56 : Cursor initial 56 b := by simpa [h] using gate
    obtain ⟨c, last, c57, argsC, dfC⟩ := increment_bucket_exact entry c56 argsB
    refine ⟨c, ?_, c57, ?_, dfC.trans (dfB.trans dfA)⟩
    · simpa only [countObservations, h, if_true] using (first.append test).append last
    · simpa [h] using argsC

theorem countObservations_public {a b : Cpu} (same : PublicEq a b) {i : Nat} (listed : i < slots) :
    countObservations a i = countObservations b i := by
  have geometry : slotBase a i = slotBase b i := by simp [slotBase, tableBase, same.stateBase]
  have item := same.slots i listed
  simp only [countObservations, tableCountObservation, bucketCountObservation, bucketTestObservations,
    scratchWord, same.pc, same.sp, same.bucket, geometry, item]

end Discv5.IPFits.X86_64
