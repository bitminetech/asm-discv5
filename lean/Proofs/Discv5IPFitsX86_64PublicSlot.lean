import Proofs.Discv5IPFitsX86_64PublicScanStart

namespace Discv5.IPFits.X86_64
open X86
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

def activityObservations (initial : Cpu) (i : Nat) : List Access :=
  [⟨sitePC initial.rip 32, 5, some (slotBase initial i + 0x68#64, 1), none⟩,
   ⟨sitePC initial.rip 33, 2, none, none⟩]

theorem test_slot_exact {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 32 s) {i : Nat} (listed : i < slots)
    (pointer : s.regs.r13 = slotBase initial i) :
    ∃ t, Replay initial.rip (returnPC initial) s (activityObservations initial i) t ∧
      Cursor initial (if (slot initial i).active then 34 else 57) t ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.flags.df = s.flags.df := by
  obtain ⟨t, trace, run, next, regs, mem, df, length⟩ := test_slot entry cursor listed pointer
  let address := slotBase initial i + 0x68#64
  let compared := (s.setFlags (Flags.sub .b (s.mem.readSize .b address) 0 s.flags)).setRip (sitePC initial.rip 33)
  have located : ({base := some .r13, disp := 0x68} : Ea).addr s (s.rip + 5#64) = address := by
    change s.regs.r13 + 0#64 + 0x68#64 = _
    rw [BitVec.add_zero, pointer]
  have effect : step (instructionAt 32) s = compared := by
    rw [show instructionAt 32 = ⟨.bin .cmp .b (.mem {base := some .r13, disp := 0x68}) (.imm 0), 5⟩ from rfl,
      step_cmp_mem_imm .b _ 0 cursor.live rfl, located, cursor.here, next_pc _ 32 33 5 (by decide)]
    rfl
  have first := cursor.retireAt entry effect
  have c33 : Cursor initial 33 compared := cursor.keep rfl rfl rfl rfl
  obtain ⟨branch, _⟩ := c33.branchAt (yes := 57) (no := 34) entry .e 2 86 (Cc.e.eval compared.flags)
    rfl rfl rfl rfl
  have ev : observe s (instructionAt 32) = ⟨sitePC initial.rip 32, 5, some (address, 1), none⟩ := by
    change (⟨s.rip, 5, some (({base := some .r13, disp := 0x68} : Ea).addr s (s.rip + 5#64), 1), none⟩ : Access) = _
    rw [located, cursor.here]
  rw [ev] at first
  have candidate := first.append branch
  have same := (run.same_length candidate (by simpa using length)).2
  rw [same] at run
  exact ⟨t, by simpa [activityObservations, address] using run, next, regs, mem, df⟩

def exclusionObservations (initial : Cpu) : List Access :=
  [⟨sitePC initial.rip 34, 3, none, none⟩, ⟨sitePC initial.rip 35, 2, none, none⟩]

theorem test_excluded_exact {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 34 s) {i : Nat}
    (pointer : s.regs.r13 = slotBase initial i) (excluded : s.regs.r12 = initial.regs.rcx) :
    ∃ t, Replay initial.rip (returnPC initial) s (exclusionObservations initial) t ∧
      Cursor initial (if slotBase initial i == initial.regs.rcx then 57 else 36) t ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.flags.df = s.flags.df := by
  obtain ⟨t, trace, run, next, regs, mem, df, length⟩ := test_excluded entry cursor pointer excluded
  let compared := (s.setFlags (Flags.sub .q s.regs.r13 s.regs.r12 s.flags)).setRip (sitePC initial.rip 35)
  have effect : step (instructionAt 34) s = compared := by
    rw [show instructionAt 34 = ⟨.bin .cmp .q (.reg .r13) (.reg .r12), 3⟩ from rfl,
      step_cmp_reg_reg .q .r13 .r12 cursor.live, cursor.here, next_pc _ 34 35 3 (by decide)]
    have full (value : Val) : value &&& 18446744073709551615#64 = value := BitVec.and_allOnes
    simp [compared, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Regs.get, Value.trunc, Size.mask, full]
  have first := cursor.retireAt entry effect
  have c35 : Cursor initial 35 compared := cursor.keep rfl rfl rfl rfl
  obtain ⟨branch, _⟩ := c35.branchAt (yes := 57) (no := 36) entry .e 2 81
    (Cc.e.eval compared.flags) rfl rfl rfl rfl
  have ev : observe s (instructionAt 34) = ⟨sitePC initial.rip 34, 3, none, none⟩ := by
    change (⟨s.rip, 3, none, none⟩ : Access) = _
    rw [cursor.here]
  rw [ev] at first
  have candidate := first.append branch
  have same := (run.same_length candidate (by simpa using length)).2
  rw [same] at run
  exact ⟨t, by simpa [exclusionObservations] using run, next, regs, mem, df⟩

def familyObservations (initial : Cpu) (i : Nat) : List Access :=
  [⟨sitePC initial.rip 36, 4, some (slotBase initial i + 0x50#64, 8), none⟩,
   ⟨sitePC initial.rip 37, 4, some (candidateBase initial + 8#64, 8), none⟩,
   ⟨sitePC initial.rip 38, 2, none, none⟩]

theorem test_family_exact {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 36 s) {i : Nat} (listed : i < slots)
    (pointer : s.regs.r13 = slotBase initial i) (candidateReg : s.regs.rbx = candidateBase initial) :
    ∃ t, Replay initial.rip (returnPC initial) s (familyObservations initial i) t ∧
      Cursor initial (if (slot initial i).endpoint.family == (candidate initial).family then 39 else 57) t ∧
      t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧
      t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧ t.mem = s.mem ∧ t.flags.df = s.flags.df := by
  obtain ⟨t, trace, run, next, rbx, rbp, r12, r13, r14, mem, df, length⟩ :=
    test_family entry cursor listed pointer candidateReg
  let slotAddress := slotBase initial i + 0x50#64
  let candidateAddress := candidateBase initial + 8#64
  have located : ({base := some .r13, disp := 0x50} : Ea).addr s (s.rip + 4#64) = slotAddress := by
    change s.regs.r13 + 0#64 + 0x50#64 = _
    rw [BitVec.add_zero, pointer]
  obtain ⟨load, c37⟩ := cursor.loadWord (j := 37) entry .rax {base := some .r13, disp := 0x50}
    slotAddress 4 (by decide) rfl located rfl rfl
  let a := moveValue s .rax (s.mem.readSize .q slotAddress) (sitePC initial.rip 37)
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
  obtain ⟨jump, _⟩ := c38.branchAt (yes := 57) (no := 39) entry .ne 2 71
    (Cc.ne.eval compared.flags) rfl rfl rfl rfl
  have ev : observe a (instructionAt 37) = ⟨sitePC initial.rip 37, 4, some (candidateAddress, 8), none⟩ := by
    change (⟨a.rip, 4, some (({base := some .rbx, disp := 8} : Ea).addr a (a.rip + 4#64), 8), none⟩ : Access) = _
    rw [locatedCandidate]
    rfl
  rw [ev] at compare
  have candidate := load.append (compare.append jump)
  have same := (run.same_length candidate (by simpa using length)).2
  rw [same] at run
  exact ⟨t, by simpa [familyObservations, slotAddress, candidateAddress] using run,
    next, rbx, rbp, r12, r13, r14, mem, df⟩

def gateObservations (initial : Cpu) (i : Nat) : List Access :=
  activityObservations initial i ++
    if (slot initial i).active then
      exclusionObservations initial ++
        if slotBase initial i == initial.regs.rcx then [] else familyObservations initial i
    else []

theorem slot_gate_exact {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 32 s) {i : Nat} {counts : Counts} (listed : i < slots)
    (args : LoopArgs initial s i counts) :
    ∃ t, Replay initial.rip (returnPC initial) s (gateObservations initial i) t ∧
      Cursor initial (if eligible initial i then 39 else 57) t ∧
      LoopArgs initial t i counts ∧ t.flags.df = s.flags.df := by
  obtain ⟨a, activity, atGate, regsA, memA, dfA⟩ := test_slot_exact entry cursor listed args.pointer
  have argsA := args.preserve (congrArg (fun r : Regs => r.rbx) regsA)
    (congrArg (fun r : Regs => r.rbp) regsA) (congrArg (fun r : Regs => r.r12) regsA)
    (congrArg (fun r : Regs => r.r13) regsA) (congrArg (fun r : Regs => r.r14) regsA) memA
  cases active : (slot initial i).active with
  | false =>
    have done : Cursor initial 57 a := by simpa [active] using atGate
    exact ⟨a, by simpa only [gateObservations, active, if_false, List.append_nil] using activity,
      by simpa [eligible, active] using done, argsA, dfA⟩
  | true =>
    have at34 : Cursor initial 34 a := by simpa [active] using atGate
    obtain ⟨b, exclusion, atExcluded, regsB, memB, dfB⟩ :=
      test_excluded_exact entry at34 argsA.pointer argsA.args.exclude
    have argsB := argsA.preserve (congrArg (fun r : Regs => r.rbx) regsB)
      (congrArg (fun r : Regs => r.rbp) regsB) (congrArg (fun r : Regs => r.r12) regsB)
      (congrArg (fun r : Regs => r.r13) regsB) (congrArg (fun r : Regs => r.r14) regsB) memB
    cases excluded : (slotBase initial i == initial.regs.rcx) with
    | true =>
      have done : Cursor initial 57 b := by simpa [excluded] using atExcluded
      refine ⟨b, ?_, ?_, argsB, dfB.trans dfA⟩
      · simpa only [gateObservations, active, excluded, if_true, List.append_nil] using activity.append exclusion
      · simpa [eligible, active, beq_iff_eq.mp excluded] using done
    | false =>
      have at36 : Cursor initial 36 b := by simpa [excluded] using atExcluded
      obtain ⟨t, family, atFamily, rbx, rbp, r12, r13, r14, mem, df⟩ :=
        test_family_exact entry at36 listed argsB.pointer argsB.args.candidate
      refine ⟨t, ?_, ?_, argsB.preserve rbx rbp r12 r13 r14 mem, df.trans (dfB.trans dfA)⟩
      · simpa only [gateObservations, active, excluded, if_true, if_false, List.append_assoc] using
          activity.append (exclusion.append family)
      · simpa [eligible, active, beq_eq_false_iff_ne.mp excluded] using atFamily

theorem gateObservations_public {a b : Cpu} (same : PublicEq a b) {i : Nat} (listed : i < slots) :
    gateObservations a i = gateObservations b i := by
  have geometry : slotBase a i = slotBase b i := by simp [slotBase, tableBase, same.stateBase]
  have item := same.slots i listed
  simp only [gateObservations, activityObservations, exclusionObservations, familyObservations,
    same.pc, same.candidateBase, same.excluded, geometry, item]

def advanceObservations (initial : Cpu) : List Access :=
  [⟨sitePC initial.rip 57, 7, none, none⟩, ⟨sitePC initial.rip 58, 3, none, none⟩,
   ⟨sitePC initial.rip 59, 2, none, none⟩]

theorem advance_slot_exact {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 57 s) {i : Nat} {counts : Counts} (listed : i < slots)
    (args : LoopArgs initial s i counts) :
    ∃ t, Replay initial.rip (returnPC initial) s (advanceObservations initial) t ∧
      Cursor initial (if i + 1 < slots then 32 else 60) t ∧
      LoopArgs initial t (i + 1) counts ∧ t.flags.df = s.flags.df := by
  obtain ⟨t, trace, run, next, argsT, df, length⟩ := advance_slot entry cursor listed args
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
  obtain ⟨jump, _⟩ := c59.branchAt (yes := 32) (no := 60) entry .ne 2 (-105)
    (Cc.ne.eval b.flags) rfl rfl rfl rfl
  have ev0 : observe s (instructionAt 57) = ⟨sitePC initial.rip 57, 7, none, none⟩ := by
    change (⟨s.rip, 7, none, none⟩ : Access) = _
    rw [cursor.here]
  have ev1 : observe a (instructionAt 58) = ⟨sitePC initial.rip 58, 3, none, none⟩ := rfl
  rw [ev0] at ran
  rw [ev1] at ranDec
  have candidate := ran.append (ranDec.append jump)
  have same := (run.same_length candidate (by simpa using length)).2
  rw [same] at run
  exact ⟨t, by simpa [advanceObservations] using run, next, argsT, df⟩

theorem ineligible_slot_round_exact {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 32 s) {i : Nat} {counts : Counts} (listed : i < slots)
    (args : LoopArgs initial s i counts) (direction : s.flags.df = false)
    (ineligible : eligible initial i = false) :
    ∃ t, Replay initial.rip (returnPC initial) s (gateObservations initial i ++ advanceObservations initial) t ∧
      Cursor initial (if i + 1 < slots then 32 else 60) t ∧
      LoopArgs initial t (i + 1) (nextCounts initial i counts) ∧ t.flags.df = false := by
  obtain ⟨a, gate, atGate, argsA, dfA⟩ := slot_gate_exact entry cursor listed args
  have at57 : Cursor initial 57 a := by simpa only [ineligible, if_false] using atGate
  obtain ⟨t, advance, next, argsT, dfT⟩ := advance_slot_exact entry at57 listed argsA
  have decomposition : slotMatches (policy initial) (candidate initial) initial.regs.rcx (slot initial i) =
      (eligible initial i && prefixMatches initial i && ((policy initial).limitLAN || !(slot initial i).endpoint.isLAN)) := rfl
  have unmatched : slotMatches (policy initial) (candidate initial) initial.regs.rcx (slot initial i) = false := by
    rw [decomposition, ineligible]
    rfl
  refine ⟨t, gate.append advance, next, ?_, dfT.trans (dfA.trans direction)⟩
  simpa [nextCounts, countSlot, unmatched] using argsT

end Discv5.IPFits.X86_64
