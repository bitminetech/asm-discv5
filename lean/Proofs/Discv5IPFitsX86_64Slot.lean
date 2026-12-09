import Proofs.Discv5IPFitsX86_64Zero

namespace Discv5.IPFits.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in)

theorem table_valid {g : Grants} {initial : Cpu} (entry : Entry g initial) :
    (tableLoan initial).Valid := by
  have fit := entry.tableValid
  change (stateBase initial + 0x830#64).toNat + slots * stride ≤ 2^64
  rw [BitVec.toNat_add]
  change ((stateBase initial).toNat + 0x830) % 2^64 + slots * stride ≤ 2^64
  rw [Nat.mod_eq_of_lt (by simp only [slots, stride] at fit; omega)]
  exact fit

theorem slot_byte {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (stable : stableBytes initial s) {i off : Nat} (listed : i < slots) (fit : off < stride) :
    s.mem.read (slotBase initial i + BitVec.ofNat 64 off) =
      initial.mem.read (slotBase initial i + BitVec.ofNat 64 off) := by
  apply stable
  apply entry.distinctStack (tableLoan initial) (by simp [codeLoans, inputLoans])
  have inside : i * stride + off < slots * stride := by
    simp only [slots, stride] at *
    omega
  have region := offset_in (table_valid entry) inside
  change (tableLoan initial).Contains (tableBase initial + BitVec.ofNat 64 (i * stride + off)) at region
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at region
  exact region

theorem slot_inside {g : Grants} {initial : Cpu} (entry : Entry g initial)
    {i off : Nat} (listed : i < slots) (fit : off < stride) :
    (tableLoan initial).Contains (slotBase initial i + BitVec.ofNat 64 off) := by
  have inside : i * stride + off < slots * stride := by
    simp only [slots, stride] at *
    omega
  have region := offset_in (table_valid entry) inside
  change (tableLoan initial).Contains (tableBase initial + BitVec.ofNat 64 (i * stride + off)) at region
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at region
  exact region

theorem slot_word {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (stable : stableBytes initial s) {i off : Nat} (listed : i < slots) (fit : off + 8 ≤ stride) :
    s.mem.readSize .q (slotBase initial i + BitVec.ofNat 64 off) =
      initial.mem.readSize .q (slotBase initial i + BitVec.ofNat 64 off) := by
  apply Discv5.Bucket.X86_64.read_word_unchanged
  intro k hk
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact slot_byte entry stable listed (by omega)

private theorem readSize_byte (m : Mem) (p : Val) :
    m.readSize .b p = (m.read p).setWidth 64 := by
  change ((0#64 <<< 8) ||| (m.read p).setWidth 64) = _
  simp

private theorem sub_byte_zero (b : BitVec 8) (f : Flags) :
    (Flags.sub .b (b.setWidth 64) 0 f).zf = (b == 0#8) := by
  change ((b.setWidth 64 - 0#64) &&& 255#64 &&& 255#64 == 0#64) = (b == 0#8)
  rw [BitVec.sub_zero, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  have mask : b.setWidth 64 &&& 255#64 = b.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    change ((b.setWidth 64).toNat &&& (2^8 - 1)) = (b.setWidth 64).toNat
    rw [Nat.and_two_pow_sub_one_eq_mod]
    have fits : b.toNat < 2^64 := Nat.lt_of_lt_of_le b.isLt (by decide)
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt b.isLt]
  rw [mask, mask]
  constructor
  · intro h
    have small := congrArg (BitVec.setWidth 8) h
    change (b.setWidth 64).setWidth 8 = (0#64).setWidth 8 at small
    rw [BitVec.setWidth_setWidth (by decide : ¬ (64 < 8 ∧ 64 < 8)), BitVec.setWidth_eq, BitVec.setWidth_zero] at small
    exact small
  · intro h
    subst b
    rfl

theorem test_slot {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 32 s) {i : Nat} (listed : i < slots)
    (pointer : s.regs.r13 = slotBase initial i) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧
      Cursor initial (if (slot initial i).active then 34 else 57) t ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.flags.df = s.flags.df ∧ trace.length = 2 := by
  let address := slotBase initial i + 0x68#64
  let compared := (s.setFlags (Flags.sub .b (s.mem.readSize .b address) 0 s.flags)).setRip (sitePC initial.rip 33)
  have located : ({base := some .r13, disp := 0x68} : Ea).addr s (s.rip + 5#64) = address := by
    change s.regs.r13 + 0#64 + 0x68#64 = _
    rw [BitVec.add_zero, pointer]
  have effect : step (instructionAt 32) s = compared := by
    rw [show instructionAt 32 = ⟨.bin .cmp .b (.mem {base := some .r13, disp := 0x68}) (.imm 0), 5⟩ from rfl,
      step_cmp_mem_imm .b _ 0 cursor.live rfl, located, cursor.here, next_pc _ 32 33 5 (by decide)]
    rfl
  have ran := cursor.retireAt entry effect
  have c33 : Cursor initial 33 compared := cursor.keep rfl rfl rfl rfl
  have tested : Cc.e.eval compared.flags = !(slot initial i).active := by
    change (Flags.sub .b (s.mem.readSize .b address) 0 s.flags).zf = _
    rw [readSize_byte, sub_byte_zero]
    have same := slot_byte entry cursor.memory (i := i) (off := 104) listed (by decide)
    change s.mem.read address = initial.mem.read address at same
    rw [same]
    change (initial.mem.read address == 0#8) = !(!(initial.mem.read address == 0#8))
    exact (Bool.not_not _).symm
  cases active : (slot initial i).active with
  | false =>
    obtain ⟨jump, c57⟩ := c33.branchAt (yes := 57) (no := 34) entry .e 2 86 true
      (by simpa [active] using tested) rfl rfl rfl
    exact ⟨_, _, ran.append jump, by simpa [active] using c57, rfl, rfl, rfl, by simp⟩
  | true =>
    obtain ⟨jump, c34⟩ := c33.branchAt (yes := 57) (no := 34) entry .e 2 86 false
      (by simpa [active] using tested) rfl rfl rfl
    exact ⟨_, _, ran.append jump, by simpa [active] using c34, rfl, rfl, rfl, by simp⟩

theorem test_excluded {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 34 s) {i : Nat}
    (pointer : s.regs.r13 = slotBase initial i) (excluded : s.regs.r12 = initial.regs.rcx) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧
      Cursor initial (if slotBase initial i == initial.regs.rcx then 57 else 36) t ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.flags.df = s.flags.df ∧ trace.length = 2 := by
  let compared := (s.setFlags (Flags.sub .q s.regs.r13 s.regs.r12 s.flags)).setRip (sitePC initial.rip 35)
  have effect : step (instructionAt 34) s = compared := by
    rw [show instructionAt 34 = ⟨.bin .cmp .q (.reg .r13) (.reg .r12), 3⟩ from rfl,
      step_cmp_reg_reg .q .r13 .r12 cursor.live, cursor.here, next_pc _ 34 35 3 (by decide)]
    have full (value : Val) : value &&& 18446744073709551615#64 = value := BitVec.and_allOnes
    simp [compared, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Regs.get, Value.trunc, Size.mask, full]
  have ran := cursor.retireAt entry effect
  have c35 : Cursor initial 35 compared := cursor.keep rfl rfl rfl rfl
  have tested : Cc.e.eval compared.flags = (slotBase initial i == initial.regs.rcx) := by
    change (Flags.sub .q s.regs.r13 s.regs.r12 s.flags).zf = _
    rw [Discv5.IPLAN.X86_64.sub_zf_q, pointer, excluded]
  obtain ⟨jump, next⟩ := c35.branchAt (yes := 57) (no := 36) entry .e 2 81
    (slotBase initial i == initial.regs.rcx) tested rfl rfl rfl
  exact ⟨_, _, ran.append jump, next, rfl, rfl, rfl, by simp⟩

theorem test_family {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 36 s) {i : Nat} (listed : i < slots)
    (pointer : s.regs.r13 = slotBase initial i) (candidateReg : s.regs.rbx = candidateBase initial) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧
      Cursor initial (if (slot initial i).endpoint.family == (candidate initial).family then 39 else 57) t ∧
      t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧
      t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧ t.mem = s.mem ∧
      t.flags.df = s.flags.df ∧ trace.length = 3 := by
  let slotAddress := slotBase initial i + 0x50#64
  let candidateAddress := candidateBase initial + 8#64
  have located : ({base := some .r13, disp := 0x50} : Ea).addr s (s.rip + 4#64) = slotAddress := by
    change s.regs.r13 + 0#64 + 0x50#64 = _
    rw [BitVec.add_zero, pointer]
  obtain ⟨load, c37⟩ := cursor.loadWord (j := 37) entry .rax {base := some .r13, disp := 0x50}
    slotAddress 4 (by decide) rfl located rfl rfl
  let a := moveValue s .rax (s.mem.readSize .q slotAddress) (sitePC initial.rip 37)
  have family : a.regs.rax = (slot initial i).endpoint.family := by
    have word := slot_word entry cursor.memory (i := i) (off := 80) listed (by decide)
    change s.mem.readSize .q slotAddress = _ at word
    change s.mem.readSize .q slotAddress = _
    simpa [slot, endpoint, slotAddress, BitVec.add_assoc] using word
  have locatedCandidate : ({base := some .rbx, disp := 8} : Ea).addr a (a.rip + 4#64) = candidateAddress := by
    change a.regs.rbx + 0#64 + 8#64 = _
    rw [BitVec.add_zero]
    exact congrArg (fun p : Val => p + 8#64) candidateReg
  let compared := (a.setFlags (Flags.sub .q a.regs.rax (a.mem.readSize .q candidateAddress) a.flags)).setRip (sitePC initial.rip 38)
  have effect : step (instructionAt 37) a = compared := by
    let ea : Ea := {base := some .rbx, disp := 8}
    let flags := Flags.sub .q (a.getReg .q .rax) (a.mem.readSize .q (ea.addr a (a.rip + 4#64))) a.flags
    have live : a.ms = none := c37.live
    have native : step ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rbx, disp := 8}), 4⟩ a =
        {a with flags := flags, rip := a.rip + 4#64} := by
      simp [step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem,
        Cpu.setFlags, Cpu.setRip, ea, flags]
    rw [show instructionAt 37 = ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rbx, disp := 8}), 4⟩ from rfl,
      native]
    dsimp only [flags, ea]
    rw [locatedCandidate, c37.here, next_pc _ 37 38 4 (by decide)]
    have full (value : Val) : value &&& 18446744073709551615#64 = value := BitVec.and_allOnes
    simp [compared, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Regs.get, Value.trunc, Size.mask, full]
  have compare := c37.retireAt entry effect
  have c38 : Cursor initial 38 compared := c37.keep rfl rfl rfl rfl
  have candidateFamily : a.mem.readSize .q candidateAddress = (candidate initial).family := by
    have word := candidate_word entry c37.memory (off := 0) (by decide)
    simpa [candidate, endpoint, candidateAddress] using word
  have tested : Cc.ne.eval compared.flags = !((slot initial i).endpoint.family == (candidate initial).family) := by
    change (!(Flags.sub .q a.regs.rax (a.mem.readSize .q candidateAddress) a.flags).zf) = _
    rw [Discv5.IPLAN.X86_64.sub_zf_q, family, candidateFamily]
  let equal := (slot initial i).endpoint.family == (candidate initial).family
  obtain ⟨jump, next⟩ := c38.branchAt (yes := 57) (no := 39) entry .ne 2 71 (!equal) tested rfl rfl rfl
  have next' : Cursor initial (if equal then 39 else 57)
      (compared.setRip (sitePC initial.rip (if !equal then 57 else 39))) := by
    cases h : equal <;> simpa [h] using next
  exact ⟨_, _, load.append (compare.append jump), next', rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩

structure LoopArgs (initial s : Cpu) (i : Nat) (counts : Counts) : Prop where
  args : Arguments initial s
  pointer : s.regs.r13 = slotBase initial i
  remaining : s.regs.r14 = BitVec.ofNat 64 (slots - i)
  prefixBits : (s.mem.readSize .q (scratchWord initial 16)).toNat = (policy initial).prefix (candidate initial)
  tableCount : s.mem.readSize .q (scratchWord initial 0) = BitVec.ofNat 64 counts.1
  bucketCount : s.mem.readSize .q (scratchWord initial 8) = BitVec.ofNat 64 counts.2

theorem LoopArgs.preserve {initial s t : Cpu} {i : Nat} {counts : Counts} (args : LoopArgs initial s i counts)
    (rbx : t.regs.rbx = s.regs.rbx) (rbp : t.regs.rbp = s.regs.rbp)
    (r12 : t.regs.r12 = s.regs.r12) (r13 : t.regs.r13 = s.regs.r13)
    (r14 : t.regs.r14 = s.regs.r14) (mem : t.mem = s.mem) : LoopArgs initial t i counts := by
  refine ⟨⟨rbx.trans args.args.candidate, rbp.trans args.args.bucket, r12.trans args.args.exclude, ?_⟩,
    r13.trans args.pointer, r14.trans args.remaining, ?_, ?_, ?_⟩
  · rw [mem]; exact args.args.state
  · rw [mem]; exact args.prefixBits
  · rw [mem]; exact args.tableCount
  · rw [mem]; exact args.bucketCount

theorem ScanStart.loop {initial s : Cpu} (start : ScanStart initial s) : LoopArgs initial s 0 (0, 0) := by
  refine ⟨start.args, ?_, ?_, start.prefixBits, start.tableCount, start.bucketCount⟩
  · simpa [slotBase] using start.pointer
  · simpa using start.remaining

def eligible (initial : Cpu) (i : Nat) : Bool :=
  (slot initial i).active && (slotBase initial i != initial.regs.rcx) &&
    ((slot initial i).endpoint.family == (candidate initial).family)

theorem slot_gate {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 32 s) {i : Nat} {counts : Counts} (listed : i < slots)
    (args : LoopArgs initial s i counts) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧
      Cursor initial (if eligible initial i then 39 else 57) t ∧
      LoopArgs initial t i counts ∧ t.flags.df = s.flags.df ∧ trace.length ≤ 7 := by
  obtain ⟨a, first, activity, atGate, regsA, memA, dfA, n⟩ := test_slot entry cursor listed args.pointer
  have argsA := args.preserve (congrArg (fun r : Regs => r.rbx) regsA)
    (congrArg (fun r : Regs => r.rbp) regsA) (congrArg (fun r : Regs => r.r12) regsA)
    (congrArg (fun r : Regs => r.r13) regsA) (congrArg (fun r : Regs => r.r14) regsA) memA
  cases active : (slot initial i).active with
  | false =>
    have done : Cursor initial 57 a := by simpa [active] using atGate
    exact ⟨a, first, activity, by simpa [eligible, active] using done, argsA, dfA, by omega⟩
  | true =>
    have at34 : Cursor initial 34 a := by simpa [active] using atGate
    obtain ⟨b, second, exclusion, atExcluded, regsB, memB, dfB, m⟩ :=
      test_excluded entry at34 argsA.pointer argsA.args.exclude
    have argsB := argsA.preserve (congrArg (fun r : Regs => r.rbx) regsB)
      (congrArg (fun r : Regs => r.rbp) regsB) (congrArg (fun r : Regs => r.r12) regsB)
      (congrArg (fun r : Regs => r.r13) regsB) (congrArg (fun r : Regs => r.r14) regsB) memB
    cases excluded : (slotBase initial i == initial.regs.rcx) with
    | true =>
      have done : Cursor initial 57 b := by simpa [excluded] using atExcluded
      refine ⟨b, _, activity.append exclusion, ?_, argsB, dfB.trans dfA, ?_⟩
      · simpa [eligible, active, beq_iff_eq.mp excluded] using done
      · simp [n, m]
    | false =>
      have at36 : Cursor initial 36 b := by simpa [excluded] using atExcluded
      obtain ⟨t, third, family, atFamily, rbx, rbp, r12, r13, r14, mem, df, k⟩ :=
        test_family entry at36 listed argsB.pointer argsB.args.candidate
      refine ⟨t, _, activity.append (exclusion.append family), ?_, argsB.preserve rbx rbp r12 r13 r14 mem,
        df.trans (dfB.trans dfA), ?_⟩
      · simpa [eligible, active, beq_eq_false_iff_ne.mp excluded] using atFamily
      · simp [n, m, k]

end Discv5.IPFits.X86_64
