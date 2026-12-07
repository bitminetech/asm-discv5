import Proofs.Discv5ActionX86_64Prepare

namespace Discv5.Action.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (immediate_sub offset_in)

set_option maxRecDepth 8000
set_option maxHeartbeats 900000

def remainingWord (s : Cpu) : Address := BitVec.ofNat 64 (available s)

theorem remaining_nat (s : Cpu) : (remainingWord s).toNat = available s := by
  have limit := (s.mem.readSize .q (buffer s)).isLt
  change capacity s < 2^64 at limit
  unfold remainingWord
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold available; omega)]

theorem remaining_word {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    s.mem.readSize .q (buffer s) - 24#64 - s.mem.readSize .q (countField s) = remainingWord s := by
  have fit := header_fit entry
  change 24 + used s ≤ capacity s at fit
  have room : 24#64 ≤ s.mem.readSize .q (buffer s) := by change 24 ≤ capacity s; omega
  have count : s.mem.readSize .q (countField s) ≤ s.mem.readSize .q (buffer s) - 24#64 := by
    change used s ≤ (s.mem.readSize .q (buffer s) - 24#64).toNat
    rw [BitVec.toNat_sub_of_le room]
    change used s ≤ capacity s - 24
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le count, BitVec.toNat_sub_of_le room, remaining_nat]
  rfl

def subtractedHeader (s : Cpu) : Cpu :=
  let u := readHeader s
  let cap := s.mem.readSize .q (buffer s)
  arithmeticAt u .rdx (cap - 24#64) (sitePC s.rip 14) (Flags.sub .q cap 24#64 u.flags)

def subtractedCount (s : Cpu) : Cpu :=
  let u := subtractedHeader s
  let cap := s.mem.readSize .q (buffer s) - 24#64
  let count := s.mem.readSize .q (countField s)
  arithmeticAt u .rdx (remainingWord s) (sitePC s.rip 15) (Flags.sub .q cap count u.flags)

def clearedResult (s : Cpu) : Cpu :=
  let u := subtractedCount s
  { arithmeticAt u .rax 0 (sitePC s.rip 16) (Flags.logic .d 0 (u.oracle.bits u.oracle.cursor) u.flags) with
    oracle := {u.oracle with cursor := u.oracle.cursor + 1} }

def comparison (s : Cpu) : Cpu :=
  let u := clearedResult s
  {u with flags := Flags.sub .q (remainingWord s) s.regs.rdx u.flags, rip := sitePC s.rip 17}

def firstBranch (s : Cpu) : Cpu :=
  {comparison s with rip := if available s < size s then sitePC s.rip 27 else sitePC s.rip 18}

def capacityTrace (s : Cpu) : List Access := [plain s 13, plain s 14, plain s 15, plain s 16, plain s 17]

theorem capacity_step13 {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    step instructions[13]! (readHeader s) = subtractedHeader s := by
  change step ⟨.bin .sub .q (.reg .rdx) (.imm 24), 4⟩ (readHeader s) = _
  rw [immediate_sub (readHeader s) .rdx 24 4 entry.running]
  change arithmeticAt (readHeader s) .rdx (s.mem.readSize .q (buffer s) - 24#64)
    (sitePC s.rip 13 + 4#64) (Flags.sub .q (s.mem.readSize .q (buffer s)) 24#64 (readHeader s).flags) = _
  rw [adjacent s.rip 13 14 4 rfl]
  rfl

theorem capacity_step14 {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    step instructions[14]! (subtractedHeader s) = subtractedCount s := by
  change step ⟨.bin .sub .q (.reg .rdx) (.reg .rcx), 3⟩ (subtractedHeader s) = _
  rw [step_sub_reg_reg (s := subtractedHeader s) (len := 3) .q .rdx .rcx entry.running]
  have rwPC : (subtractedHeader s).rip + 3#64 = sitePC s.rip 15 := adjacent s.rip 14 15 3 rfl
  rw [rwPC]
  simp only [Cpu.getReg, Value.trunc_q, Value.writeView_q, Flags.subResult]
  change arithmeticAt (subtractedHeader s) .rdx
    (s.mem.readSize .q (buffer s) - 24#64 - s.mem.readSize .q (countField s)) (sitePC s.rip 15)
    (Flags.sub .q (s.mem.readSize .q (buffer s) - 24#64) (s.mem.readSize .q (countField s)) (subtractedHeader s).flags) = _
  rw [remaining_word entry]
  rfl

theorem capacity_step15 (s : Cpu) (live : (subtractedCount s).ms = none) :
    step instructions[15]! (subtractedCount s) = clearedResult s := by
  change step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ (subtractedCount s) = _
  rw [step_xor_reg_reg (s := subtractedCount s) (len := 2) .d .rax .rax live]
  have rwPC : (subtractedCount s).rip + 2#64 = sitePC s.rip 16 := adjacent s.rip 15 16 2 rfl
  rw [rwPC, BitVec.xor_self]
  rfl

theorem capacity_step16 (s : Cpu) (live : (clearedResult s).ms = none) :
    step instructions[16]! (clearedResult s) = comparison s := by
  change step ⟨.bin .cmp .q (.reg .rdx) (.reg .rbp), 3⟩ (clearedResult s) = _
  rw [step_cmp_reg_reg (s := clearedResult s) (len := 3) .q .rdx .rbp live]
  have rwPC : (clearedResult s).rip + 3#64 = sitePC s.rip 17 := adjacent s.rip 16 17 3 rfl
  rw [rwPC]
  simp only [Cpu.getReg, Value.trunc_q]
  rfl

private theorem take_capacity_branch (u : Cpu) (live : u.ms = none) (dst fall : Address)
    (jump : u.rip + 2#64 + 35#64 = dst) (walk : u.rip + 2#64 = fall)
    (allowed : canonical dst = true) (test : Prop) [Decidable test]
    (flags : Cc.b.eval u.flags = decide test) :
    step ⟨.jcc .b 35, 2⟩ u = {u with rip := if test then dst else fall} := by
  have address : canonical (u.rip + 2#64 + 35#64) = true := jump.symm ▸ allowed
  refine (step_jcc (s := u) (len := 2) .b 35 live (fun _ => address)).trans ?_
  change {u with rip := if Cc.b.eval u.flags then u.rip + 2#64 + 35#64 else u.rip + 2#64} = _
  rw [jump, walk, flags]
  by_cases h : test
  · simp only [h, decide_true, if_true]
  · simp only [h, decide_false, Bool.false_eq_true, if_false]

theorem comparison_live (s : Cpu) : (comparison s).ms = s.ms := by
  dsimp only [comparison, clearedResult, subtractedCount, subtractedHeader, arithmeticAt, registerAt,
    readHeader, copiedArgs, Discv5.Bucket.X86_64.withGap, Discv5.Bucket.X86_64.afterPush]

theorem comparison_test (s : Cpu) : Cc.b.eval (comparison s).flags = decide (available s < size s) := by
  change decide (Value.uval .q (remainingWord s) < Value.uval .q s.regs.rdx) = _
  simp only [Value.uval, Value.trunc_q, remaining_nat, size]
  rfl

theorem capacity_step17 {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    step instructions[17]! (comparison s) = firstBranch s := by
  change step ⟨.jcc .b 35, 2⟩ (comparison s) = _
  have targetPC : (comparison s).rip + 2#64 + 35#64 = sitePC s.rip 27 := branch_at_capacity s.rip
  have canonicalTarget : canonical (sitePC s.rip 27) = true := by
    have byte : (callerCode s).Contains (sitePC s.rip 27) :=
      offset_in entry.callerValid (i := 85) (by change 85 < 100; decide)
    exact (entry.codeGrant _ (.inl byte)).2
  have fall : (comparison s).rip + 2#64 = sitePC s.rip 18 := adjacent s.rip 17 18 2 rfl
  exact take_capacity_branch (comparison s) ((comparison_live s).trans entry.running)
    (sitePC s.rip 27) (sitePC s.rip 18) targetPC fall canonicalTarget (available s < size s) (comparison_test s)

theorem capacity_replay13 {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    Replay s.rip (continuation s) (readHeader s) [plain s 13] (subtractedHeader s) := by
  exact run_site (u := readHeader s) (t := subtractedHeader s) entry
    (private_frame entry 6 (by decide)) 13 entry.running rfl (plain s 13) (capacity_step13 entry) rfl

theorem capacity_replay14 {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    Replay s.rip (continuation s) (subtractedHeader s) [plain s 14] (subtractedCount s) := by
  exact run_site (u := subtractedHeader s) (t := subtractedCount s) entry
    (private_frame entry 6 (by decide)) 14 entry.running rfl (plain s 14) (capacity_step14 entry) rfl

theorem capacity_replay15 {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    Replay s.rip (continuation s) (subtractedCount s) [plain s 15] (clearedResult s) := by
  have liveEq : (subtractedCount s).ms = s.ms := by
    dsimp only [comparison, clearedResult, subtractedCount, subtractedHeader, arithmeticAt, registerAt,
      readHeader, copiedArgs, Discv5.Bucket.X86_64.withGap, Discv5.Bucket.X86_64.afterPush]
  have memEq : (subtractedCount s).mem = Discv5.Bucket.X86_64.spills s 6 := by
    dsimp only [comparison, clearedResult, subtractedCount, subtractedHeader, arithmeticAt, registerAt,
      readHeader, copiedArgs, Discv5.Bucket.X86_64.withGap, Discv5.Bucket.X86_64.afterPush]
  have live := liveEq.trans entry.running
  have frame : AuthorityFrame s (subtractedCount s).mem := memEq.symm ▸ private_frame entry 6 (by decide)
  exact run_site (u := subtractedCount s) (t := clearedResult s) entry frame 15 live rfl
    (plain s 15) (capacity_step15 s live) rfl

theorem capacity_replay16 {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    Replay s.rip (continuation s) (clearedResult s) [plain s 16] (comparison s) := by
  have liveEq : (clearedResult s).ms = s.ms := by
    dsimp only [comparison, clearedResult, subtractedCount, subtractedHeader, arithmeticAt, registerAt,
      readHeader, copiedArgs, Discv5.Bucket.X86_64.withGap, Discv5.Bucket.X86_64.afterPush]
  have memEq : (clearedResult s).mem = Discv5.Bucket.X86_64.spills s 6 := by
    dsimp only [comparison, clearedResult, subtractedCount, subtractedHeader, arithmeticAt, registerAt,
      readHeader, copiedArgs, Discv5.Bucket.X86_64.withGap, Discv5.Bucket.X86_64.afterPush]
  have live := liveEq.trans entry.running
  have frame : AuthorityFrame s (clearedResult s).mem := memEq.symm ▸ private_frame entry 6 (by decide)
  exact run_site (u := clearedResult s) (t := comparison s) entry frame 16 live rfl
    (plain s 16) (capacity_step16 s live) rfl

theorem capacity_replay17 {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    Replay s.rip (continuation s) (comparison s) [plain s 17] (firstBranch s) := by
  exact run_site (u := comparison s) (t := firstBranch s) entry
    (private_frame entry 6 (by decide)) 17 ((comparison_live s).trans entry.running) rfl (plain s 17) (capacity_step17 entry) rfl

theorem compare_capacity {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    Replay s.rip (continuation s) (readHeader s) (capacityTrace s) (firstBranch s) := by
  exact Replay.append (capacity_replay13 entry) (Replay.append (capacity_replay14 entry)
    (Replay.append (capacity_replay15 entry) (Replay.append (capacity_replay16 entry) (capacity_replay17 entry))))

end Discv5.Action.X86_64
