import Proofs.Discv5IPFitsX86_64BypassGrants

namespace Discv5.IPFits.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

theorem test_limit_granted {g : Grants} {initial s : Cpu} {check branch skip compare : Site}
    (entry : Entry g initial) (cursor : Cursor initial check s) (limit : Val)
    (known : s.regs.rdx = limit) (jump : Val)
    (testCode : instructionAt check = ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩)
    (testNext : offsets[check.val]! + 3 = offsets[branch.val]!)
    (jumpCode : instructionAt branch = ⟨.jcc .e jump, 2⟩)
    (yes : BitVec.ofNat 64 (offsets[branch.val]! + 2) + jump = BitVec.ofNat 64 offsets[skip.val]!)
    (no : offsets[branch.val]! + 2 = offsets[compare.val]!) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧
      Cursor initial (if limit == 0 then skip else compare) t ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ trace.length = 2 ∧ ∀ event ∈ trace, Granted g initial event := by
  let tested := (s.undefBit.snd.setFlags
    (Flags.logic .q (s.regs.rdx &&& s.regs.rdx) s.undefBit.fst s.flags)).setRip (sitePC initial.rip branch)
  have pc : s.rip + 3#64 = sitePC initial.rip branch := by rw [cursor.here, next_pc _ _ _ 3 testNext]
  have effect : step (instructionAt check) s = tested := by
    rw [testCode, step_test_reg_reg .q .rdx .rdx cursor.live]
    have full (value : Val) : value &&& 18446744073709551615#64 = value := BitVec.and_allOnes
    simp [tested, pc, Cpu.getReg, Cpu.undefBit, Oracle.draw, Cpu.setFlags, Cpu.setRip,
      Value.trunc, Size.mask, full, Regs.get]
  have ran := cursor.retireAt entry effect
  have cb : Cursor initial branch tested := cursor.keep rfl rfl rfl rfl
  have decision : Cc.e.eval tested.flags = (limit == 0) := by
    change (Flags.logic .q (s.regs.rdx &&& s.regs.rdx) _ _).zf = _
    have full (value : Val) : value &&& (18446744073709551615 : Val) = value := BitVec.and_allOnes
    simp only [Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, Size.mask, BitVec.and_self, full]
    rw [known]
  obtain ⟨taken, next⟩ := cb.branchAt (yes := skip) (no := compare) entry .e 2 jump
    (limit == 0) decision jumpCode no yes
  refine ⟨_, _, ran.append taken, next, rfl, rfl, by simp, ?_⟩

  have firstGrant : Granted g initial (observe s (instructionAt check)) := by
    rw [testCode]
    change Granted g initial ⟨s.rip, 3, none, none⟩
    rw [cursor.here]
    simpa only [testCode] using no_data_grant entry check
  have branchGrant : Granted g initial ⟨sitePC initial.rip branch, 2, none, none⟩ := by
    simpa only [jumpCode] using no_data_grant entry branch
  intro event member
  simp only [List.mem_append, List.mem_singleton] at member
  rcases member with h | h
  · exact h ▸ firstGrant
  · exact h ▸ branchGrant

theorem compare_limit_granted {g : Grants} {initial s : Cpu} {check branch pass fail : Site}
    (entry : Entry g initial) (cursor : Cursor initial check s) (limit : Val) (used off len : Nat)
    (known : s.regs.rdx = limit) (count : s.mem.readSize .q (scratchWord initial (BitVec.ofNat 64 off)) = BitVec.ofNat 64 used)
    (bound : used < 2^64) (fit : off + 8 ≤ 40) (jump : Val)
    (cmpCode : instructionAt check = ⟨.bin .cmp .q (.mem {base := some .rsp, disp := BitVec.ofNat 64 off}) (.reg .rdx), len⟩)
    (cmpNext : offsets[check.val]! + len = offsets[branch.val]!)
    (jumpCode : instructionAt branch = ⟨.jcc .ae jump, 2⟩)
    (yes : BitVec.ofNat 64 (offsets[branch.val]! + 2) + jump = BitVec.ofNat 64 offsets[fail.val]!)
    (no : offsets[branch.val]! + 2 = offsets[pass.val]!) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧
      Cursor initial (if used < limit.toNat then pass else fail) t ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ trace.length = 2 ∧ ∀ event ∈ trace, Granted g initial event := by
  let address := scratchWord initial (BitVec.ofNat 64 off)
  let tested := (s.setFlags (Flags.sub .q (s.mem.readSize .q address) s.regs.rdx s.flags)).setRip (sitePC initial.rip branch)
  have located : ({base := some .rsp, disp := BitVec.ofNat 64 off} : Ea).addr s (s.rip + BitVec.ofNat 64 len) = address := by
    change s.regs.rsp + 0#64 + BitVec.ofNat 64 off = _
    rw [BitVec.add_zero, cursor.sp]
    rfl
  have effect : step (instructionAt check) s = tested := by
    rw [cmpCode]
    simp [step, Cpu.stopped, cursor.live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem,
      Cpu.getReg, Cpu.setFlags, Cpu.setRip, Value.trunc, Size.mask]
    change ({base := some .rsp, disp := BitVec.ofNat 64 off} : Ea).offset s
      (s.rip + BitVec.ofNat 64 len) = address at located
    rw [located, cursor.here, next_pc _ _ _ _ cmpNext]
    have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
    simp [tested, Cpu.setFlags, Cpu.setRip, Regs.get, full, cursor.live]
  have ran := cursor.retireAt entry effect
  have cb : Cursor initial branch tested := cursor.keep rfl rfl rfl rfl
  have carry (left right : Val) (flags : Flags) :
      (Flags.sub .q left right flags).cf = decide (left.toNat < right.toNat) := by
    have mask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes
    simp [Flags.sub, Flags.subCF, Value.uval, Value.trunc, Size.mask, mask]
  have decision : Cc.ae.eval tested.flags = !(decide (used < limit.toNat)) := by
    change (!(Flags.sub .q (s.mem.readSize .q address) s.regs.rdx s.flags).cf) = _
    rw [carry, count, known, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  obtain ⟨taken, next⟩ := cb.branchAt (yes := fail) (no := pass) entry .ae 2 jump
    (!(decide (used < limit.toNat))) decision jumpCode no yes
  have next' : Cursor initial (if used < limit.toNat then pass else fail)
      (tested.setRip (sitePC initial.rip (if !(decide (used < limit.toNat)) then fail else pass))) := by
    by_cases h : used < limit.toNat <;> simpa [h] using next
  refine ⟨_, _, ran.append taken, next', rfl, rfl, by simp, ?_⟩

  have firstGrant : Granted g initial (observe s (instructionAt check)) := by
    rw [cmpCode]
    change Granted g initial ⟨s.rip, len, some (({base := some .rsp, disp := BitVec.ofNat 64 off} : Ea).addr s (s.rip + BitVec.ofNat 64 len), 8), none⟩
    rw [located, cursor.here]
    refine ⟨?_, ?_, ?_⟩
    · simpa only [cmpCode] using caller_code_grant entry check
    · intro p width same
      simp only [Option.some.injEq, Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same.symm
      apply read_grant entry
      right; right; right; right; left
      intro j hj
      exact workInside (workWord (off := off) entry fit j hj)
    · simp
  have branchGrant : Granted g initial ⟨sitePC initial.rip branch, 2, none, none⟩ := by
    simpa only [jumpCode] using no_data_grant entry branch
  intro event member
  simp only [List.mem_append, List.mem_singleton] at member
  rcases member with h | h
  · exact h ▸ firstGrant
  · exact h ▸ branchGrant

theorem prepare_decision_granted {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 60 s) {counts : Counts} (args : LoopArgs initial s slots counts) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧ Cursor initial 63 t ∧
      t.regs.rax = 0 ∧ t.regs.rcx = stateBase initial ∧
      t.regs.rdx = (policy initial).tableLimit ∧
      t.mem.readSize .q (scratchWord initial 0) = BitVec.ofNat 64 counts.1 ∧
      t.mem.readSize .q (scratchWord initial 8) = BitVec.ofNat 64 counts.2 ∧ trace.length = 3 ∧ ∀ event ∈ trace, Granted g initial event := by
  let a : Cpu := {s with
    regs := s.regs.set .rax 0
    flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}
    rip := sitePC initial.rip 61}
  have effect : step (instructionAt 60) s = a := by
    rw [show instructionAt 60 = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ from rfl,
      step_xor_reg_reg .d .rax .rax cursor.live, cursor.here, next_pc _ 60 61 2 (by decide)]
    simp [a, Value.trunc, Value.writeView, Cpu.getReg]
  have zero := cursor.retireAt entry effect
  have c61 : Cursor initial 61 a := cursor.keep rfl rfl rfl rfl
  let state := scratchWord initial 24
  have stateAddress : ({base := some .rsp, disp := 24} : Ea).addr a (a.rip + 5#64) = state := by
    change a.regs.rsp + 0#64 + 24#64 = _
    rw [BitVec.add_zero, c61.sp]
    rfl
  obtain ⟨stateRead, c62⟩ := c61.loadWord (j := 62) entry .rcx {base := some .rsp, disp := 24}
    state 5 (by decide) rfl stateAddress rfl rfl
  let b := moveValue a .rcx (a.mem.readSize .q state) (sitePC initial.rip 62)
  have base : b.regs.rcx = stateBase initial := args.args.state
  let address := stateBase initial + 0x810#64
  have tableAddress : ({base := some .rcx, disp := 0x810} : Ea).addr b (b.rip + 7#64) = address := by
    change b.regs.rcx + 0#64 + 0x810#64 = _
    rw [BitVec.add_zero, base]
  obtain ⟨tableRead, c63⟩ := c62.loadWord (j := 63) entry .rdx {base := some .rcx, disp := 0x810}
    address 7 (by decide) rfl tableAddress rfl rfl
  have table : b.mem.readSize .q address = (policy initial).tableLimit := by
    have word := policy_word entry c62.memory (off := 8) (by decide)
    have same : stateBase initial + 0x808#64 + BitVec.ofNat 64 8 = address := by
      rw [BitVec.add_assoc]
      rfl
    rw [same] at word
    exact word
  refine ⟨_, _, zero.append (stateRead.append tableRead), c63, rfl, base, table, args.tableCount,
    args.bucketCount, by simp, ?_⟩

  have zeroGrant : Granted g initial (observe s (instructionAt 60)) := by
    change Granted g initial ⟨s.rip, 2, none, none⟩
    rw [cursor.here]
    exact no_data_grant entry 60
  have stateGrant : Granted g initial ⟨sitePC initial.rip 61, 5, some (state, 8), none⟩ := by
    refine ⟨caller_code_grant entry 61, ?_, ?_⟩
    · intro p width same
      simp only [Option.some.injEq, Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same.symm
      apply read_grant entry
      right; right; right; right; left
      intro j fit
      exact workInside (workWord (off := 24) entry (by decide) j fit)
    · simp
  have tableGrant : Granted g initial ⟨sitePC initial.rip 62, 7, some (address, 8), none⟩ := by
    refine ⟨caller_code_grant entry 62, ?_, ?_⟩
    · intro p width same
      simp only [Option.some.injEq, Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same.symm
      apply read_grant entry
      right; right; left
      intro j fit
      have position : address + BitVec.ofNat 64 j = (policyLoan initial).base + BitVec.ofNat 64 (8+j) := by
        change stateBase initial + 0x810#64 + BitVec.ofNat 64 j =
          (stateBase initial + 0x808#64) + BitVec.ofNat 64 (8+j)
        bv_omega
      rw [position]
      exact Discv5.Bucket.X86_64.offset_in (policy_valid entry) (by change 8 + j < 40; omega)
    · simp
  intro event member
  simp only [List.mem_append, List.mem_singleton] at member
  rcases member with h | h | h
  · exact h ▸ zeroGrant
  · exact h ▸ stateGrant
  · exact h ▸ tableGrant

theorem limit_gate_granted {g : Grants} {initial s : Cpu} {check branch compare cmpBranch pass fail : Site}
    (entry : Entry g initial) (cursor : Cursor initial check s) (limit : Val) (used off len : Nat)
    (known : s.regs.rdx = limit) (count : s.mem.readSize .q (scratchWord initial (BitVec.ofNat 64 off)) = BitVec.ofNat 64 used)
    (bound : used < 2^64) (fit : off + 8 ≤ 40) (skipJump failJump : Val)
    (testCode : instructionAt check = ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩)
    (testNext : offsets[check.val]! + 3 = offsets[branch.val]!)
    (skipCode : instructionAt branch = ⟨.jcc .e skipJump, 2⟩)
    (skipYes : BitVec.ofNat 64 (offsets[branch.val]! + 2) + skipJump = BitVec.ofNat 64 offsets[pass.val]!)
    (skipNo : offsets[branch.val]! + 2 = offsets[compare.val]!)
    (cmpCode : instructionAt compare = ⟨.bin .cmp .q (.mem {base := some .rsp, disp := BitVec.ofNat 64 off}) (.reg .rdx), len⟩)
    (cmpNext : offsets[compare.val]! + len = offsets[cmpBranch.val]!)
    (failCode : instructionAt cmpBranch = ⟨.jcc .ae failJump, 2⟩)
    (failYes : BitVec.ofNat 64 (offsets[cmpBranch.val]! + 2) + failJump = BitVec.ofNat 64 offsets[fail.val]!)
    (failNo : offsets[cmpBranch.val]! + 2 = offsets[pass.val]!) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧
      Cursor initial (if allows limit used then pass else fail) t ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ trace.length ≤ 4 ∧ ∀ event ∈ trace, Granted g initial event := by
  obtain ⟨a, first, ran, gate, regs, mem, n, grantA⟩ := test_limit_granted (skip := pass) (compare := compare) entry cursor limit known skipJump testCode testNext skipCode skipYes skipNo
  cases zero : (limit == 0) with
  | true =>
    have cpass : Cursor initial pass a := by simpa only [zero, if_true] using gate
    exact ⟨a, first, ran, by simpa only [allows, zero, Bool.true_or, if_true] using cpass, regs, mem, by omega, grantA⟩
  | false =>
    have ccmp : Cursor initial compare a := by simpa only [zero, Bool.false_eq_true, if_false] using gate
    have knownA : a.regs.rdx = limit := (congrArg Regs.rdx regs).trans known
    have countA : a.mem.readSize .q (scratchWord initial (BitVec.ofNat 64 off)) = BitVec.ofNat 64 used := by rw [mem]; exact count
    obtain ⟨b, second, done, final, regsB, memB, m, grantB⟩ := compare_limit_granted (pass := pass) (fail := fail)
      entry ccmp limit used off len knownA countA bound fit failJump cmpCode cmpNext failCode failYes failNo
    refine ⟨b, first ++ second, ran.append done, ?_, regsB.trans regs, memB.trans mem, ?_, ?_⟩
    · simpa only [allows, zero, Bool.false_or, decide_eq_true_eq] using final
    · simp [n, m]
    · intro event member
      rcases List.mem_append.mp member with h | h
      · exact grantA event h
      · exact grantB event h

theorem result_gates_granted {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 60 s) {counts : Counts} (args : LoopArgs initial s slots counts)
    (tableBound : counts.1 < 2^64) (bucketBound : counts.2 < 2^64) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧ t.rip = returnPC initial ∧
      t.regs.rax = (if within (policy initial) counts then 1 else 0) ∧
      t.regs.rsp = initial.regs.rsp + 8#64 ∧ restoredRegisters initial t ∧ stableBytes initial t ∧
      t.ms = none ∧ trace.length ≤ 21 ∧ ∀ event ∈ trace, Granted g initial event := by
  obtain ⟨a, first, prepared, c63, zero, base, table, tcount, bcount, firstLen, grantA⟩ := prepare_decision_granted entry cursor args
  obtain ⟨b, tableTrace, tableRun, tableGate, regsB, memB, tableLen, grantB⟩ :=
    limit_gate_granted (branch := 64) (compare := 65) (cmpBranch := 66) (pass := 67) (fail := 73)
      entry c63 (policy initial).tableLimit counts.1 0 4 table tcount tableBound (by decide) 6 24
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have valueB : b.regs.rax = 0 := (congrArg Regs.rax regsB).trans zero
  have baseB : b.regs.rcx = stateBase initial := (congrArg Regs.rcx regsB).trans base
  have countB : b.mem.readSize .q (scratchWord initial 8) = BitVec.ofNat 64 counts.2 := by rw [memB]; exact bcount
  cases tableOK : allows (policy initial).tableLimit counts.1 with
  | false =>
    have c73 : Cursor initial 73 b := by simpa only [tableOK, Bool.false_eq_true, if_false] using tableGate
    obtain ⟨tail, finished, tailLen, restored, sp, value, stable, running, grantTail⟩ := finish_granted entry c73
    have no : within (policy initial) counts = false := by
      change (allows (policy initial).tableLimit counts.1 && allows (policy initial).bucketLimit counts.2) = false
      rw [tableOK]; rfl
    refine ⟨_, _, (prepared.append tableRun).append finished, rfl, ?_, sp, restored, stable, running, ?_, ?_⟩
    · simpa [no] using value.trans valueB
    · simp only [List.length_append, firstLen, tailLen]; omega
    · intro event member
      simp only [List.mem_append, or_assoc] at member
      rcases member with h | h | h
      · exact grantA event h
      · exact grantB event h
      · exact grantTail event h
  | true =>
    have c67 : Cursor initial 67 b := by simpa only [tableOK, if_true] using tableGate
    let address := stateBase initial + 0x808#64
    have located : ({base := some .rcx, disp := 0x808} : Ea).addr b (b.rip + 7#64) = address := by
      change b.regs.rcx + 0#64 + 0x808#64 = _
      rw [BitVec.add_zero, baseB]
    obtain ⟨load, c68⟩ := c67.loadWord (j := 68) entry .rdx {base := some .rcx, disp := 0x808}
      address 7 (by decide) rfl located rfl rfl
    let c := moveValue b .rdx (b.mem.readSize .q address) (sitePC initial.rip 68)
    have bucket : c.regs.rdx = (policy initial).bucketLimit := by
      have word := policy_word entry c67.memory (off := 0) (by decide)
      simpa [address, policy] using word
    have ccount : c.mem.readSize .q (scratchWord initial 8) = BitVec.ofNat 64 counts.2 := countB
    obtain ⟨d, bucketTrace, bucketRun, bucketGate, regsD, memD, bucketLen, grantD⟩ :=
      limit_gate_granted (branch := 69) (compare := 70) (cmpBranch := 71) (pass := 72) (fail := 73)
        entry c68 (policy initial).bucketLimit counts.2 8 5 bucket ccount bucketBound (by decide) 7 5
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have valueD : d.regs.rax = 0 := (congrArg Regs.rax regsD).trans valueB
    have inside : within (policy initial) counts = allows (policy initial).bucketLimit counts.2 := by
      change (allows (policy initial).tableLimit counts.1 && allows (policy initial).bucketLimit counts.2) = _
      rw [tableOK]; rfl
    have loadGrant : Granted g initial ⟨sitePC initial.rip 67, 7, some (address, 8), none⟩ := by
      refine ⟨caller_code_grant entry 67, ?_, ?_⟩
      · intro p width same
        simp only [Option.some.injEq, Prod.mk.injEq] at same
        obtain ⟨rfl, rfl⟩ := same.symm
        apply read_grant entry
        right; right; left
        intro j fit
        exact Discv5.Bucket.X86_64.offset_in (policy_valid entry) (by change j < 40; omega)
      · simp
    cases bucketOK : allows (policy initial).bucketLimit counts.2 with
    | false =>
      have c73 : Cursor initial 73 d := by simpa only [bucketOK, Bool.false_eq_true, if_false] using bucketGate
      obtain ⟨tail, finished, tailLen, restored, sp, value, stable, running, grantTail⟩ := finish_granted entry c73
      refine ⟨_, _, prepared.append (tableRun.append (load.append (bucketRun.append finished))), rfl, ?_, sp, restored, stable, running, ?_, ?_⟩
      · simpa [inside, bucketOK] using value.trans valueD
      · simp only [List.length_append, List.length_cons, List.length_nil, firstLen, tailLen]; omega
      · intro event member
        simp only [List.mem_append, List.mem_singleton] at member
        rcases member with h | h | h | h | h
        · exact grantA event h
        · exact grantB event h
        · exact h ▸ loadGrant
        · exact grantD event h
        · exact grantTail event h
    | true =>
      have c72 : Cursor initial 72 d := by simpa only [bucketOK, if_true] using bucketGate
      obtain ⟨t, tail, finished, pc, value, sp, restored, stable, running, tailLen, grantTail⟩ := accept_granted entry c72
      refine ⟨t, _, prepared.append (tableRun.append (load.append (bucketRun.append finished))), pc, ?_, sp, restored, stable, running, ?_, ?_⟩
      · simpa [inside, bucketOK] using value
      · simp only [List.length_append, List.length_cons, List.length_nil, firstLen, tailLen]; omega
      · intro event member
        simp only [List.mem_append, List.mem_singleton] at member
        rcases member with h | h | h | h | h
        · exact grantA event h
        · exact grantB event h
        · exact h ▸ loadGrant
        · exact grantD event h
        · exact grantTail event h

end Discv5.IPFits.X86_64
