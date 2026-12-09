import Proofs.Discv5IPFitsX86_64Count

namespace Discv5.IPFits.X86_64

open X86

set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

theorem advance_slot {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 57 s) {i : Nat} {counts : Counts} (listed : i < slots)
    (args : LoopArgs initial s i counts) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧
      Cursor initial (if i + 1 < slots then 32 else 60) t ∧
      LoopArgs initial t (i + 1) counts ∧ t.flags.df = s.flags.df ∧ trace.length = 3 := by
  let a := (((s.setFlags (Flags.add .q s.regs.r13 448 s.flags)).setReg .q .r13
    (s.regs.r13 + 448)).setRip (sitePC initial.rip 58))
  have effect : step (instructionAt 57) s = a := by
    rw [show instructionAt 57 = ⟨.bin .add .q (.reg .r13) (.imm 448), 7⟩ from rfl,
      Discv5.Bucket.X86_64.immediate_add s .r13 448 7 cursor.live,
      cursor.here, next_pc _ 57 58 7 (by decide)]
    rfl
  have ran := cursor.retireAt entry effect
  have c58 : Cursor initial 58 a := cursor.keep rfl rfl rfl rfl
  let b : Cpu := {a with
    regs := a.regs.set .r14 (a.regs.r14 - 1)
    flags := Flags.dec .q a.regs.r14 a.flags
    rip := sitePC initial.rip 59}
  have effectDec : step (instructionAt 58) a = b := by
    rw [show instructionAt 58 = ⟨.un .dec .q (.reg .r14), 3⟩ from rfl,
      step_dec_reg .q .r14 c58.live, c58.here, next_pc _ 58 59 3 (by decide)]
    simp [b, Cpu.getReg, Regs.get, Flags.subResult, Value.writeView_q]
  have ranDec := c58.retireAt entry effectDec
  have c59 : Cursor initial 59 b := c58.keep rfl rfl rfl rfl
  have remainder : a.regs.r14 = BitVec.ofNat 64 (slots - i) := args.remaining
  have lastTest : Cc.ne.eval b.flags = decide (i + 1 < slots) := by
    change (!(Flags.sub .q a.regs.r14 1 a.flags).zf) = _
    rw [Discv5.IPLAN.X86_64.sub_zf_q, remainder]
    simp only [slots] at *
    have range : i < 442 := listed
    have bound : 442 - i < 2^64 := by omega
    have eqbit : (BitVec.ofNat 64 (442 - i) == 1#64) = decide (442 - i = 1) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro h
        have n := congrArg BitVec.toNat h
        simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] using n
      · intro h
        rw [h]
    change (!(BitVec.ofNat 64 (442 - i) == 1#64)) = _
    rw [eqbit]
    by_cases h : i + 1 < 442
    · have n : 442 - i ≠ 1 := by omega
      simp [h, n]
    · have n : 442 - i = 1 := by omega
      simp [h, n]
  obtain ⟨jump, next⟩ := c59.branchAt (yes := 32) (no := 60) entry .ne 2 (-105)
    (decide (i + 1 < slots)) lastTest rfl rfl rfl
  refine ⟨_, _, ran.append (ranDec.append jump), ?_, ?_, rfl, by simp⟩
  · simpa using next
  · refine ⟨⟨args.args.candidate, args.args.bucket, args.args.exclude, args.args.state⟩, ?_, ?_,
      args.prefixBits, args.tableCount, args.bucketCount⟩
    · change s.regs.r13 + 448#64 = slotBase initial (i + 1)
      rw [args.pointer]
      simp [slotBase, stride, Nat.add_mul, BitVec.ofNat_add, BitVec.add_assoc]
    · change s.regs.r14 - 1#64 = BitVec.ofNat 64 (slots - (i + 1))
      rw [args.remaining]
      have eqn : slots - i = (slots - (i + 1)) + 1 := by omega
      rw [eqn, BitVec.ofNat_add]
      bv_decide

def nextCounts (s : Cpu) (i : Nat) (counts : Counts) : Counts :=
  countSlot (policy s) (candidate s) s.regs.rdx s.regs.rcx counts (slot s i)

theorem slot_round {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 32 s) {i : Nat} {counts : Counts} (listed : i < slots)
    (args : LoopArgs initial s i counts) (direction : s.flags.df = false) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧
      Cursor initial (if i + 1 < slots then 32 else 60) t ∧
      LoopArgs initial t (i + 1) (nextCounts initial i counts) ∧
      t.flags.df = false ∧ trace.length ≤ 236 := by
  obtain ⟨a, first, ran, gate, argsA, dfA, bound⟩ := slot_matches_gate entry cursor listed args direction
  cases matched : slotMatches (policy initial) (candidate initial) initial.regs.rcx (slot initial i) with
  | false =>
    have c57 : Cursor initial 57 a := by simpa [matched] using gate
    obtain ⟨t, tail, done, next, argsT, dfT, len⟩ := advance_slot entry c57 listed argsA
    refine ⟨t, first ++ tail, ran.append done, next, ?_, dfT.trans dfA, ?_⟩
    · simpa [nextCounts, countSlot, matched] using argsT
    · simp only [List.length_append, len]; omega
  | true =>
    have c52 : Cursor initial 52 a := by simpa [matched] using gate
    obtain ⟨b, mid, counted, c57, argsB, dfB, lenB⟩ := count_matching_slot entry c52 listed argsA
    obtain ⟨t, tail, done, next, argsT, dfT, len⟩ := advance_slot entry c57 listed argsB
    refine ⟨t, first ++ mid ++ tail, (ran.append counted).append done, next, ?_, dfT.trans (dfB.trans dfA), ?_⟩
    · simpa [nextCounts, countSlot, matched] using argsT
    · simp only [List.length_append, len]; omega

def slotList (s : Cpu) : List Slot := List.ofFn (fun i : Fin slots => slot s i.val)

def slotFold (s : Cpu) (offset : Nat) (counts : Counts) : Counts :=
  ((slotList s).drop offset).foldl (countSlot (policy s) (candidate s) s.regs.rdx s.regs.rcx) counts

theorem slotFold_step (s : Cpu) (i : Nat) (listed : i < slots) (counts : Counts) :
    slotFold s i counts = slotFold s (i + 1) (nextCounts s i counts) := by
  unfold slotFold
  have inside : i < (slotList s).length := by simpa [slotList] using listed
  rw [List.drop_eq_getElem_cons inside]
  simp [slotList, List.getElem_ofFn, nextCounts]

theorem slotFold_done (s : Cpu) (counts : Counts) : slotFold s slots counts = counts := by
  unfold slotFold
  rw [List.drop_eq_nil_iff.mpr (by simp [slotList])]
  rfl

theorem scan_loop {g : Grants} {initial : Cpu} (entry : Entry g initial)
    (remaining : Nat) {s : Cpu} {i : Nat} {counts : Counts}
    (listed : i < slots) (fuel : remaining + i + 1 = slots)
    (cursor : Cursor initial 32 s) (args : LoopArgs initial s i counts) (direction : s.flags.df = false) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧
      Cursor initial 60 t ∧ LoopArgs initial t slots (slotFold initial i counts) ∧
      t.flags.df = false ∧ trace.length ≤ 236 * (remaining + 1) := by
  induction remaining generalizing i s counts with
  | zero =>
    obtain ⟨t, trace, walked, next, a, df, bound⟩ := slot_round entry cursor listed args direction
    have exit : ¬ i + 1 < slots := by omega
    have finished : i + 1 = slots := by omega
    have c60 : Cursor initial 60 t := by simpa only [if_neg exit] using next
    have a := finished ▸ a
    rw [slotFold_step _ _ listed, finished, slotFold_done]
    exact ⟨t, trace, walked, c60, a, df, bound⟩
  | succ n ih =>
    obtain ⟨u, first, prefixRun, next, a, df, bound⟩ := slot_round entry cursor listed args direction
    have enough : i + 1 < slots := by omega
    have nextFuel : n + (i + 1) + 1 = slots := by omega
    have loop : Cursor initial 32 u := by simpa only [if_pos enough] using next
    obtain ⟨t, tail, suffix, endCursor, final, finalDf, tailBound⟩ := ih enough nextFuel loop a df
    rw [slotFold_step _ _ listed]
    refine ⟨t, first ++ tail, prefixRun.append suffix, endCursor, final, finalDf, ?_⟩
    rw [List.length_append]
    omega

end Discv5.IPFits.X86_64
