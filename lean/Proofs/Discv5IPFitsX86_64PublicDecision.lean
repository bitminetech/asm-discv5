import Proofs.Discv5IPFitsX86_64PublicCandidate

namespace Discv5.IPFits.X86_64
open X86
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

def decisionPrepObservations (initial : Cpu) : List Access :=
  [⟨sitePC initial.rip 60, 2, none, none⟩,
   ⟨sitePC initial.rip 61, 5, some (scratchWord initial 24, 8), none⟩,
   ⟨sitePC initial.rip 62, 7, some (stateBase initial + 0x810#64, 8), none⟩]

theorem prepare_decision_exact {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 60 s) {counts : Counts} (args : LoopArgs initial s slots counts) :
    ∃ t, Replay initial.rip (returnPC initial) s (decisionPrepObservations initial) t ∧ Cursor initial 63 t ∧
      t.regs.rax = 0 ∧ t.regs.rcx = stateBase initial ∧ t.regs.rdx = (policy initial).tableLimit ∧
      t.mem.readSize .q (scratchWord initial 0) = BitVec.ofNat 64 counts.1 ∧
      t.mem.readSize .q (scratchWord initial 8) = BitVec.ofNat 64 counts.2 := by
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
  have ev : observe s (instructionAt 60) = ⟨sitePC initial.rip 60, 2, none, none⟩ := by
    change (⟨s.rip, 2, none, none⟩ : Access) = _
    rw [cursor.here]
  rw [ev] at zero
  exact ⟨_, by simpa [decisionPrepObservations, state, address] using zero.append (stateRead.append tableRead),
    c63, rfl, base, table, args.tableCount, args.bucketCount⟩

def limitTestObservations (initial : Cpu) (check branch : Site) : List Access :=
  [⟨sitePC initial.rip check, 3, none, none⟩, ⟨sitePC initial.rip branch, 2, none, none⟩]

theorem test_limit_exact {g : Grants} {initial s : Cpu} {check branch skip compare : Site}
    (entry : Entry g initial) (cursor : Cursor initial check s) (limit : Val)
    (known : s.regs.rdx = limit) (jump : Val)
    (testCode : instructionAt check = ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩)
    (testNext : offsets[check.val]! + 3 = offsets[branch.val]!)
    (jumpCode : instructionAt branch = ⟨.jcc .e jump, 2⟩)
    (yes : BitVec.ofNat 64 (offsets[branch.val]! + 2) + jump = BitVec.ofNat 64 offsets[skip.val]!)
    (no : offsets[branch.val]! + 2 = offsets[compare.val]!) :
    ∃ t, Replay initial.rip (returnPC initial) s (limitTestObservations initial check branch) t ∧
      Cursor initial (if limit == 0 then skip else compare) t ∧ t.regs = s.regs ∧ t.mem = s.mem := by
  obtain ⟨t, trace, run, next, regs, mem, length⟩ :=
    test_limit entry cursor limit known jump testCode testNext jumpCode yes no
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
  obtain ⟨taken, _⟩ := cb.branchAt (yes := skip) (no := compare) entry .e 2 jump
    (Cc.e.eval tested.flags) rfl jumpCode no yes
  have ev : observe s (instructionAt check) = ⟨sitePC initial.rip check, 3, none, none⟩ := by
    rw [testCode]
    change (⟨s.rip, 3, none, none⟩ : Access) = _
    rw [cursor.here]
  rw [ev] at ran
  have candidate := ran.append taken
  have same := (run.same_length candidate (by simpa using length)).2
  rw [same] at run
  exact ⟨t, by simpa [limitTestObservations] using run, next, regs, mem⟩

def limitCompareObservations (initial : Cpu) (check branch : Site) (off len : Nat) : List Access :=
  [⟨sitePC initial.rip check, len, some (scratchWord initial (BitVec.ofNat 64 off), 8), none⟩,
   ⟨sitePC initial.rip branch, 2, none, none⟩]

theorem compare_limit_exact {g : Grants} {initial s : Cpu} {check branch pass fail : Site}
    (entry : Entry g initial) (cursor : Cursor initial check s) (limit : Val) (used off len : Nat)
    (known : s.regs.rdx = limit) (count : s.mem.readSize .q (scratchWord initial (BitVec.ofNat 64 off)) = BitVec.ofNat 64 used)
    (bound : used < 2^64) (jump : Val)
    (cmpCode : instructionAt check = ⟨.bin .cmp .q (.mem {base := some .rsp, disp := BitVec.ofNat 64 off}) (.reg .rdx), len⟩)
    (cmpNext : offsets[check.val]! + len = offsets[branch.val]!)
    (jumpCode : instructionAt branch = ⟨.jcc .ae jump, 2⟩)
    (yes : BitVec.ofNat 64 (offsets[branch.val]! + 2) + jump = BitVec.ofNat 64 offsets[fail.val]!)
    (no : offsets[branch.val]! + 2 = offsets[pass.val]!) :
    ∃ t, Replay initial.rip (returnPC initial) s (limitCompareObservations initial check branch off len) t ∧
      Cursor initial (if used < limit.toNat then pass else fail) t ∧ t.regs = s.regs ∧ t.mem = s.mem := by
  obtain ⟨t, trace, run, next, regs, mem, length⟩ :=
    compare_limit entry cursor limit used off len known count bound jump cmpCode cmpNext jumpCode yes no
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
  obtain ⟨taken, _⟩ := cb.branchAt (yes := fail) (no := pass) entry .ae 2 jump
    (Cc.ae.eval tested.flags) rfl jumpCode no yes
  have ev : observe s (instructionAt check) = ⟨sitePC initial.rip check, len, some (address, 8), none⟩ := by
    rw [cmpCode]
    change (⟨s.rip, len, some (({base := some .rsp, disp := BitVec.ofNat 64 off} : Ea).addr s (s.rip + BitVec.ofNat 64 len), 8), none⟩ : Access) = _
    rw [located, cursor.here]
  rw [ev] at ran
  have candidate := ran.append taken
  have same := (run.same_length candidate (by simpa using length)).2
  rw [same] at run
  exact ⟨t, by simpa [limitCompareObservations, address] using run, next, regs, mem⟩

def limitGateObservations (initial : Cpu) (check branch compare cmpBranch : Site) (off len : Nat) (limit : Val) : List Access :=
  limitTestObservations initial check branch ++
    if limit == 0 then [] else limitCompareObservations initial compare cmpBranch off len

theorem limit_gate_exact {g : Grants} {initial s : Cpu} {check branch compare cmpBranch pass fail : Site}
    (entry : Entry g initial) (cursor : Cursor initial check s) (limit : Val) (used off len : Nat)
    (known : s.regs.rdx = limit) (count : s.mem.readSize .q (scratchWord initial (BitVec.ofNat 64 off)) = BitVec.ofNat 64 used)
    (bound : used < 2^64) (skipJump failJump : Val)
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
    ∃ t, Replay initial.rip (returnPC initial) s (limitGateObservations initial check branch compare cmpBranch off len limit) t ∧
      Cursor initial (if allows limit used then pass else fail) t ∧ t.regs = s.regs ∧ t.mem = s.mem := by
  obtain ⟨a, ran, gate, regs, mem⟩ := test_limit_exact (skip := pass) (compare := compare) entry cursor limit known skipJump testCode testNext skipCode skipYes skipNo
  cases zero : (limit == 0) with
  | true =>
    have cpass : Cursor initial pass a := by simpa only [zero, if_true] using gate
    exact ⟨a, by simpa only [limitGateObservations, zero, if_true, List.append_nil] using ran, by simpa only [allows, zero, Bool.true_or, if_true] using cpass, regs, mem⟩
  | false =>
    have ccmp : Cursor initial compare a := by simpa only [zero, Bool.false_eq_true, if_false] using gate
    have knownA : a.regs.rdx = limit := (congrArg Regs.rdx regs).trans known
    have countA : a.mem.readSize .q (scratchWord initial (BitVec.ofNat 64 off)) = BitVec.ofNat 64 used := by rw [mem]; exact count
    obtain ⟨b, done, final, regsB, memB⟩ := compare_limit_exact (pass := pass) (fail := fail)
      entry ccmp limit used off len knownA countA bound failJump cmpCode cmpNext failCode failYes failNo
    refine ⟨b, ?_, ?_, regsB.trans regs, memB.trans mem⟩
    · simpa only [limitGateObservations, zero, if_false] using ran.append done
    · simpa only [allows, zero, Bool.false_or, decide_eq_true_eq] using final

def resultObservations (initial : Cpu) (counts : Counts) : List Access :=
  decisionPrepObservations initial ++
  limitGateObservations initial 63 64 65 66 0 4 (policy initial).tableLimit ++
  if allows (policy initial).tableLimit counts.1 then
    [⟨sitePC initial.rip 67, 7, some (stateBase initial + 0x808#64, 8), none⟩] ++
    limitGateObservations initial 68 69 70 71 8 5 (policy initial).bucketLimit ++
    if allows (policy initial).bucketLimit counts.2 then
      ⟨sitePC initial.rip 72, 5, none, none⟩ :: finishObservations initial
    else finishObservations initial
  else finishObservations initial

theorem result_gates_exact {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 60 s) {counts : Counts} (args : LoopArgs initial s slots counts)
    (tableBound : counts.1 < 2^64) (bucketBound : counts.2 < 2^64) :
    ∃ t, Replay initial.rip (returnPC initial) s (resultObservations initial counts) t ∧ t.rip = returnPC initial := by
  obtain ⟨a, prepared, c63, zero, base, table, tcount, bcount⟩ := prepare_decision_exact entry cursor args
  obtain ⟨b, tableRun, tableGate, regsB, memB⟩ :=
    limit_gate_exact (branch := 64) (compare := 65) (cmpBranch := 66) (pass := 67) (fail := 73)
      entry c63 (policy initial).tableLimit counts.1 0 4 table tcount tableBound 6 24
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have baseB : b.regs.rcx = stateBase initial := (congrArg Regs.rcx regsB).trans base
  have countB : b.mem.readSize .q (scratchWord initial 8) = BitVec.ofNat 64 counts.2 := by rw [memB]; exact bcount
  cases tableOK : allows (policy initial).tableLimit counts.1 with
  | false =>
    have c73 : Cursor initial 73 b := by simpa only [tableOK, Bool.false_eq_true, if_false] using tableGate
    have finished := finish_exact entry c73
    refine ⟨finishState initial b, ?_, rfl⟩
    simpa only [resultObservations, tableOK, if_false, List.append_assoc] using
      (prepared.append tableRun).append finished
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
    obtain ⟨d, bucketRun, bucketGate, _, _⟩ :=
      limit_gate_exact (branch := 69) (compare := 70) (cmpBranch := 71) (pass := 72) (fail := 73)
        entry c68 (policy initial).bucketLimit counts.2 8 5 bucket ccount bucketBound 7 5
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    cases bucketOK : allows (policy initial).bucketLimit counts.2 with
    | false =>
      have c73 : Cursor initial 73 d := by simpa only [bucketOK, Bool.false_eq_true, if_false] using bucketGate
      have finished := finish_exact entry c73
      refine ⟨finishState initial d, ?_, rfl⟩
      simpa only [resultObservations, tableOK, bucketOK, if_true, if_false, address, List.append_assoc] using
        prepared.append (tableRun.append (load.append (bucketRun.append finished)))
    | true =>
      have c72 : Cursor initial 72 d := by simpa only [bucketOK, if_true] using bucketGate
      obtain ⟨t, finished, pc⟩ := accept_exact entry c72
      refine ⟨t, ?_, pc⟩
      simpa only [resultObservations, tableOK, bucketOK, if_true, address, List.append_assoc] using
        prepared.append (tableRun.append (load.append (bucketRun.append finished)))

theorem resultObservations_public {a b : Cpu} (same : PublicEq a b) (counts : Counts) :
    resultObservations a counts = resultObservations b counts := by
  simp only [resultObservations, decisionPrepObservations, limitGateObservations, limitTestObservations,
    limitCompareObservations, finishObservations, popEvents_public same, scratchWord, same.pc, same.sp,
    same.stateBase, same.policy]

end Discv5.IPFits.X86_64
