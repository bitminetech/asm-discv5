import Proofs.Discv5IPFitsX86_64ZeroGrants
import Proofs.Discv5IPFitsX86_64Slot

namespace Discv5.IPFits.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 6500

theorem slot_event_grant {g : Grants} {initial : Cpu} (entry : Entry g initial) (site : Site)
    {i off width : Nat} (listed : i < slots) (fit : off + width ≤ stride) :
    Granted g initial ⟨sitePC initial.rip site, (instructionAt site).len,
      some (slotBase initial i + BitVec.ofNat 64 off, width), none⟩ := by
  refine ⟨caller_code_grant entry site, ?_, ?_⟩
  · intro p n same
    simp only [Option.some.injEq, Prod.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same.symm
    apply read_grant entry
    right; right; right; left
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact slot_inside entry listed (by omega)
  · simp

theorem test_slot_granted {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 32 s) {i : Nat} (listed : i < slots)
    (pointer : s.regs.r13 = slotBase initial i) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧
      Cursor initial (if (slot initial i).active then 34 else 57) t ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.flags.df = s.flags.df ∧ trace.length = 2 ∧
      ∀ event ∈ trace, Granted g initial event := by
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
  have ran := cursor.retireAt entry effect
  have c33 : Cursor initial 33 compared := cursor.keep rfl rfl rfl rfl
  obtain ⟨jump, _⟩ := c33.branchAt (yes := 57) (no := 34) entry .e 2 86
    (Cc.e.eval compared.flags) rfl rfl rfl rfl
  have candidate := ran.append jump
  have traceEq := (run.same_length candidate (by simpa using length)).2
  refine ⟨t, trace, run, next, regs, mem, df, length, ?_⟩
  rw [traceEq]
  have readGrant : Granted g initial (observe s (instructionAt 32)) := by
    change Granted g initial ⟨s.rip, 5, some (({base := some .r13, disp := 0x68} : Ea).addr s (s.rip + 5#64), 1), none⟩
    rw [located, cursor.here]
    exact slot_event_grant entry 32 listed (by decide : 104 + 1 ≤ stride)
  intro event member
  simp only [List.mem_append, List.mem_singleton] at member
  rcases member with h | h
  · exact h ▸ readGrant
  · exact h ▸ no_data_grant entry 33


theorem test_excluded_granted {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 34 s) {i : Nat}
    (pointer : s.regs.r13 = slotBase initial i) (excluded : s.regs.r12 = initial.regs.rcx) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧
      Cursor initial (if slotBase initial i == initial.regs.rcx then 57 else 36) t ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.flags.df = s.flags.df ∧ trace.length = 2 ∧
      ∀ event ∈ trace, Granted g initial event := by
  obtain ⟨t, trace, run, next, regs, mem, df, length⟩ := test_excluded entry cursor pointer excluded
  let compared := (s.setFlags (Flags.sub .q s.regs.r13 s.regs.r12 s.flags)).setRip (sitePC initial.rip 35)
  have effect : step (instructionAt 34) s = compared := by
    rw [show instructionAt 34 = ⟨.bin .cmp .q (.reg .r13) (.reg .r12), 3⟩ from rfl,
      step_cmp_reg_reg .q .r13 .r12 cursor.live, cursor.here, next_pc _ 34 35 3 (by decide)]
    have full (value : Val) : value &&& 18446744073709551615#64 = value := BitVec.and_allOnes
    simp [compared, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Regs.get, Value.trunc, Size.mask, full]
  have ran := cursor.retireAt entry effect
  have c35 : Cursor initial 35 compared := cursor.keep rfl rfl rfl rfl
  obtain ⟨jump, _⟩ := c35.branchAt (yes := 57) (no := 36) entry .e 2 81
    (Cc.e.eval compared.flags) rfl rfl rfl rfl
  have candidate := ran.append jump
  have traceEq := (run.same_length candidate (by simpa using length)).2
  refine ⟨t, trace, run, next, regs, mem, df, length, ?_⟩
  rw [traceEq]
  have firstGrant : Granted g initial (observe s (instructionAt 34)) := by
    change Granted g initial ⟨s.rip, 3, none, none⟩
    rw [cursor.here]
    exact no_data_grant entry 34
  intro event member
  simp only [List.mem_append, List.mem_singleton] at member
  rcases member with h | h
  · exact h ▸ firstGrant
  · exact h ▸ no_data_grant entry 35

theorem test_family_granted {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 36 s) {i : Nat} (listed : i < slots)
    (pointer : s.regs.r13 = slotBase initial i) (candidateReg : s.regs.rbx = candidateBase initial) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧
      Cursor initial (if (slot initial i).endpoint.family == (candidate initial).family then 39 else 57) t ∧
      t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧
      t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧ t.mem = s.mem ∧
      t.flags.df = s.flags.df ∧ trace.length = 3 ∧ ∀ event ∈ trace, Granted g initial event := by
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
  refine ⟨_, _, load.append (compare.append jump), next', rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp, ?_⟩

  have slotGrant : Granted g initial ⟨sitePC initial.rip 36, 4, some (slotAddress, 8), none⟩ := by
    exact slot_event_grant entry 36 listed (by decide : 80 + 8 ≤ stride)
  have candidateGrant : Granted g initial (observe a (instructionAt 37)) := by
    change Granted g initial ⟨a.rip, 4, some (({base := some .rbx, disp := 8} : Ea).addr a (a.rip + 4#64), 8), none⟩
    rw [locatedCandidate, c37.here]
    refine ⟨caller_code_grant entry 37, ?_, ?_⟩
    · intro p width same
      simp only [Option.some.injEq, Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same.symm
      apply read_grant entry
      right; left
      intro j fit
      exact Discv5.Bucket.X86_64.offset_in (candidate_valid entry) (by change j < 24; omega)
    · simp
  intro event member
  simp only [List.mem_append, List.mem_singleton] at member
  rcases member with h | h | h
  · exact h ▸ slotGrant
  · exact h ▸ candidateGrant
  · exact h ▸ no_data_grant entry 38

theorem slot_gate_granted {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 32 s) {i : Nat} {counts : Counts} (listed : i < slots)
    (args : LoopArgs initial s i counts) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧
      Cursor initial (if eligible initial i then 39 else 57) t ∧
      LoopArgs initial t i counts ∧ t.flags.df = s.flags.df ∧ trace.length ≤ 7 ∧ ∀ event ∈ trace, Granted g initial event := by
  obtain ⟨a, first, activity, atGate, regsA, memA, dfA, n, grantA⟩ := test_slot_granted entry cursor listed args.pointer
  have argsA := args.preserve (congrArg (fun r : Regs => r.rbx) regsA)
    (congrArg (fun r : Regs => r.rbp) regsA) (congrArg (fun r : Regs => r.r12) regsA)
    (congrArg (fun r : Regs => r.r13) regsA) (congrArg (fun r : Regs => r.r14) regsA) memA
  cases active : (slot initial i).active with
  | false =>
    have done : Cursor initial 57 a := by simpa [active] using atGate
    exact ⟨a, first, activity, by simpa [eligible, active] using done, argsA, dfA, by omega, grantA⟩
  | true =>
    have at34 : Cursor initial 34 a := by simpa [active] using atGate
    obtain ⟨b, second, exclusion, atExcluded, regsB, memB, dfB, m, grantB⟩ :=
      test_excluded_granted entry at34 argsA.pointer argsA.args.exclude
    have argsB := argsA.preserve (congrArg (fun r : Regs => r.rbx) regsB)
      (congrArg (fun r : Regs => r.rbp) regsB) (congrArg (fun r : Regs => r.r12) regsB)
      (congrArg (fun r : Regs => r.r13) regsB) (congrArg (fun r : Regs => r.r14) regsB) memB
    cases excluded : (slotBase initial i == initial.regs.rcx) with
    | true =>
      have done : Cursor initial 57 b := by simpa [excluded] using atExcluded
      refine ⟨b, _, activity.append exclusion, ?_, argsB, dfB.trans dfA, ?_, ?_⟩
      · simpa [eligible, active, beq_iff_eq.mp excluded] using done
      · simp [n, m]
      · intro e seen
        rcases List.mem_append.mp seen with h | h
        · exact grantA e h
        · exact grantB e h
    | false =>
      have at36 : Cursor initial 36 b := by simpa [excluded] using atExcluded
      obtain ⟨t, third, family, atFamily, rbx, rbp, r12, r13, r14, mem, df, k, grantC⟩ :=
        test_family_granted entry at36 listed argsB.pointer argsB.args.candidate
      refine ⟨t, _, activity.append (exclusion.append family), ?_, argsB.preserve rbx rbp r12 r13 r14 mem,
        df.trans (dfB.trans dfA), ?_, ?_⟩
      · simpa [eligible, active, beq_eq_false_iff_ne.mp excluded] using atFamily
      · simp [n, m, k]
      · intro e seen
        simp only [List.mem_append] at seen
        rcases seen with h | h | h
        · exact grantA e h
        · exact grantB e h
        · exact grantC e h

end Discv5.IPFits.X86_64
