import Proofs.Discv5IPFitsX86_64SlotLANCall

namespace Discv5.IPFits.X86_64

open X86

set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

theorem scratch_write_keep (s : Cpu) (initial : Cpu) (written observed : Nat) (value : Val)
    (w : written = 0 ∨ written = 8) (r : observed = 0 ∨ observed = 8 ∨ observed = 16 ∨ observed = 24)
    (different : written ≠ observed) :
    (s.mem.writeSize .q (scratchWord initial (BitVec.ofNat 64 written)) value).readSize .q
        (scratchWord initial (BitVec.ofNat 64 observed)) =
      s.mem.readSize .q (scratchWord initial (BitVec.ofNat 64 observed)) := by
  apply Discv5.Bucket.X86_64.read_word_unchanged
  intro k hk
  apply Discv5.Bucket.X86_64.writeN_outside
  intro i hi impossible
  change i < 8 at hi
  have ks : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  have is : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases w with rfl | rfl <;> rcases r with rfl | rfl | rfl | rfl <;>
    first | contradiction | (rcases ks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases is with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [scratchWord] at impossible <;> bv_decide)

theorem increment_scratch {g : Grants} {initial s : Cpu} {i j : Site}
    (entry : Entry g initial) (cursor : Cursor initial i s) (off : Nat) (len : Nat)
    (encoding : instructionAt i = ⟨.un .inc .q (.mem {base := some .rsp, disp := BitVec.ofNat 64 off}), len⟩)
    (delta : offsets[i.val]! + len = offsets[j.val]!) (fit : off + 8 ≤ 40) :
    let address := scratchWord initial (BitVec.ofNat 64 off)
    let old := s.mem.readSize .q address
    let t := {(s.setFlags (Flags.inc .q old s.flags)) with
      mem := s.mem.writeSize .q address (old + 1#64), rip := sitePC initial.rip j}
    Replay initial.rip (returnPC initial) s [⟨sitePC initial.rip i, len, some (address, 8), some (address, 8)⟩] t ∧
      Cursor initial j t := by
  let ea : Ea := {base := some .rsp, disp := BitVec.ofNat 64 off}
  let address := scratchWord initial (BitVec.ofNat 64 off)
  let old := s.mem.readSize .q address
  let t := {(s.setFlags (Flags.inc .q old s.flags)) with
    mem := s.mem.writeSize .q address (old + 1#64), rip := sitePC initial.rip j}
  have located : ea.addr s (s.rip + BitVec.ofNat 64 len) = address := by
    change s.regs.rsp + 0#64 + BitVec.ofNat 64 off = _
    rw [BitVec.add_zero, cursor.sp]
    rfl
  have native : step (instructionAt i) s = t := by
    rw [encoding]
    simp [step, Cpu.stopped, cursor.live, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem,
      Cpu.setFlags, Cpu.setRip, Flags.addResult, Value.trunc, Size.mask]
    change ({base := some .rsp, disp := BitVec.ofNat 64 off} : Ea).offset s
      (s.rip + BitVec.ofNat 64 len) = address at located
    rw [located, cursor.here, next_pc _ _ _ _ delta]
    have full (value : Val) : value &&& 18446744073709551615#64 = value := BitVec.and_allOnes
    simp [t, old, Cpu.setFlags, cursor.live, Ea.offset, Regs.get, cursor.sp, full]
    rfl
  have ran := cursor.retireAt entry native
  rw [encoding] at ran
  change Replay initial.rip (returnPC initial) s
    [⟨s.rip, len, some (ea.addr s (s.rip + BitVec.ofNat 64 len), 8),
      some (ea.addr s (s.rip + BitVec.ofNat 64 len), 8)⟩] t at ran
  rw [located, cursor.here] at ran
  exact ⟨ran, cursor.storeFrame rfl rfl rfl rfl (workWord (off := off) entry fit)⟩

theorem increment_table {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 52 s) {i : Nat} {counts : Counts} (args : LoopArgs initial s i counts) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧ Cursor initial 53 t ∧
      LoopArgs initial t i (counts.1 + 1, counts.2) ∧ t.flags.df = s.flags.df ∧ trace.length = 1 := by
  obtain ⟨ran, c53⟩ := increment_scratch (j := 53) entry cursor 0 4 rfl rfl (by decide)
  let address := scratchWord initial 0
  let old := s.mem.readSize .q address
  let t := {(s.setFlags (Flags.inc .q old s.flags)) with
    mem := s.mem.writeSize .q address (old + 1#64), rip := sitePC initial.rip 53}
  have keep (off : Nat) (member : off = 8 ∨ off = 16 ∨ off = 24) :
      t.mem.readSize .q (scratchWord initial (BitVec.ofNat 64 off)) =
        s.mem.readSize .q (scratchWord initial (BitVec.ofNat 64 off)) := by
    exact scratch_write_keep s initial 0 off _ (Or.inl rfl) (by rcases member with rfl | rfl | rfl <;> simp)
      (by rcases member with rfl | rfl | rfl <;> decide)
  have stored : t.mem.readSize .q address = old + 1#64 := Discv5.Bucket.X86_64.read_write_word _ _ _
  refine ⟨t, _, ran, c53, ?_, rfl, rfl⟩
  refine ⟨⟨args.args.candidate, args.args.bucket, args.args.exclude, (keep 24 (by simp)).trans args.args.state⟩,
    args.pointer, args.remaining, (congrArg BitVec.toNat (keep 16 (by simp))).trans args.prefixBits, ?_,
    (keep 8 (by simp)).trans args.bucketCount⟩
  change t.mem.readSize .q address = _
  rw [stored, show old = BitVec.ofNat 64 counts.1 from args.tableCount, ← BitVec.ofNat_add]

theorem increment_bucket {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 56 s) {i : Nat} {counts : Counts} (args : LoopArgs initial s i counts) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧ Cursor initial 57 t ∧
      LoopArgs initial t i (counts.1, counts.2 + 1) ∧ t.flags.df = s.flags.df ∧ trace.length = 1 := by
  obtain ⟨ran, c57⟩ := increment_scratch (j := 57) entry cursor 8 5 rfl rfl (by decide)
  let address := scratchWord initial 8
  let old := s.mem.readSize .q address
  let t := {(s.setFlags (Flags.inc .q old s.flags)) with
    mem := s.mem.writeSize .q address (old + 1#64), rip := sitePC initial.rip 57}
  have keep (off : Nat) (member : off = 0 ∨ off = 16 ∨ off = 24) :
      t.mem.readSize .q (scratchWord initial (BitVec.ofNat 64 off)) =
        s.mem.readSize .q (scratchWord initial (BitVec.ofNat 64 off)) := by
    exact scratch_write_keep s initial 8 off _ (Or.inr rfl) (by rcases member with rfl | rfl | rfl <;> simp)
      (by rcases member with rfl | rfl | rfl <;> decide)
  have stored : t.mem.readSize .q address = old + 1#64 := Discv5.Bucket.X86_64.read_write_word _ _ _
  refine ⟨t, _, ran, c57, ?_, rfl, rfl⟩
  refine ⟨⟨args.args.candidate, args.args.bucket, args.args.exclude, (keep 24 (by simp)).trans args.args.state⟩,
    args.pointer, args.remaining, (congrArg BitVec.toNat (keep 16 (by simp))).trans args.prefixBits, (keep 0 (by simp)).trans args.tableCount, ?_⟩
  change t.mem.readSize .q address = _
  rw [stored, show old = BitVec.ofNat 64 counts.2 from args.bucketCount, ← BitVec.ofNat_add]

theorem test_bucket {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 53 s) {i : Nat} {counts : Counts} (listed : i < slots)
    (args : LoopArgs initial s i counts) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧
      Cursor initial (if ((slot initial i).bucket.zeroExtend 64 == initial.regs.rdx) then 56 else 57) t ∧
      LoopArgs initial t i counts ∧ t.flags.df = s.flags.df ∧ trace.length = 3 := by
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
  refine ⟨_, _, ran.append (ranCmp.append jump), next', ?_, rfl, by simp⟩
  exact args.preserve rfl rfl rfl rfl rfl rfl

theorem count_matching_slot {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 52 s) {i : Nat} {counts : Counts} (listed : i < slots)
    (args : LoopArgs initial s i counts) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧ Cursor initial 57 t ∧
      LoopArgs initial t i (counts.1 + 1,
        counts.2 + if (slot initial i).bucket.zeroExtend 64 == initial.regs.rdx then 1 else 0) ∧
      t.flags.df = s.flags.df ∧ trace.length ≤ 5 := by
  obtain ⟨a, first, ran, c53, argsA, dfA, lenA⟩ := increment_table entry cursor args
  obtain ⟨b, test, ranTest, gate, argsB, dfB, lenB⟩ := test_bucket entry c53 listed argsA
  cases h : ((slot initial i).bucket.zeroExtend 64 == initial.regs.rdx) with
  | false =>
    have c57 : Cursor initial 57 b := by simpa [h] using gate
    refine ⟨b, first ++ test, ran.append ranTest, c57, ?_, dfB.trans dfA, ?_⟩
    · simpa [h] using argsB
    · simp [lenA, lenB]
  | true =>
    have c56 : Cursor initial 56 b := by simpa [h] using gate
    obtain ⟨c, last, ranLast, c57, argsC, dfC, lenC⟩ := increment_bucket entry c56 argsB
    refine ⟨c, first ++ test ++ last, (ran.append ranTest).append ranLast, c57, ?_, dfC.trans (dfB.trans dfA), ?_⟩
    · simpa [h] using argsC
    · simp [lenA, lenB, lenC]

end Discv5.IPFits.X86_64
