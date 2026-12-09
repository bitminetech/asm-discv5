import Proofs.Discv5IPFitsX86_64Closure

namespace Discv5.IPFits.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in read_write_word)
open Discv5.IPLAN.X86_64 (sub_zf_q)

def prepareObservations (initial : Cpu) : List Access :=
  pushTrace initial 6 ++ [⟨sitePC initial.rip 6, 4, none, none⟩,
    ⟨sitePC initial.rip 7, 3, none, none⟩, ⟨sitePC initial.rip 8, 3, none, none⟩,
    ⟨sitePC initial.rip 9, 3, none, none⟩, ⟨sitePC initial.rip 10, 3, none, none⟩,
    ⟨sitePC initial.rip 11, 4, some (context initial, 8), none⟩,
    ⟨sitePC initial.rip 12, 5, none, some (scratchWord initial 24, 8)⟩]

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1800000 in
theorem prepare_exact {g : Grants} {initial : Cpu} (entry : Entry g initial) :
    ∃ s, Replay initial.rip (returnPC initial) initial (prepareObservations initial) s ∧
      Cursor initial 13 s ∧ Arguments initial s ∧ s.regs.rax = stateBase initial ∧
      s.flags.df = initial.flags.df := by
  let first := afterStack initial
  obtain ⟨arg0, c8⟩ := (start_cursor entry).moveReg (j := 8) entry .r15 .rdi 3 (by decide) rfl rfl
  let a := moveValue first .r15 first.regs.rdi (sitePC initial.rip 8)
  obtain ⟨arg1, c9⟩ := c8.moveReg (j := 9) entry .rbx .rsi 3 (by decide) rfl rfl
  let b := moveValue a .rbx a.regs.rsi (sitePC initial.rip 9)
  obtain ⟨arg2, c10⟩ := c9.moveReg (j := 10) entry .rbp .rdx 3 (by decide) rfl rfl
  let c := moveValue b .rbp b.regs.rdx (sitePC initial.rip 10)
  obtain ⟨arg3, c11⟩ := c10.moveReg (j := 11) entry .r12 .rcx 3 (by decide) rfl rfl
  let d := moveValue c .r12 c.regs.rcx (sitePC initial.rip 11)
  have ptr : ({base := some .r15, disp := 8} : Ea).addr d (d.rip + 4#64) = context initial := by
    change initial.regs.rdi + 0#64 + 8#64 = _
    rw [BitVec.add_zero]
    rfl
  obtain ⟨read, c12⟩ := c11.loadWord (j := 12) entry .rax {base := some .r15, disp := 8}
    (context initial) 4 (by decide) rfl ptr rfl rfl
  let e := moveValue d .rax (d.mem.readSize .q (context initial)) (sitePC initial.rip 12)
  have at12 : Cursor initial 12 e := c12
  have addr : ({base := some .rsp, disp := 24} : Ea).addr e (e.rip + 5#64) = scratchWord initial 24 := by
    change e.regs.rsp + 0#64 + 24#64 = _
    rw [BitVec.add_zero, at12.sp]
    rfl
  obtain ⟨store, c13⟩ := at12.storeReg (j := 13) entry .rax {base := some .rsp, disp := 24}
    (scratchWord initial 24) 5 rfl addr rfl rfl (workWord (off := 24) entry (by decide))
  let f := {e with mem := e.mem.writeSize .q (scratchWord initial 24) e.regs.rax, rip := sitePC initial.rip 13}
  have actual : e.regs.rax = stateBase initial := context_unchanged entry c11.memory
  have stored : f.mem.readSize .q (scratchWord initial 24) = stateBase initial :=
    (read_write_word _ _ _).trans actual
  have e0 : observe first (instructionAt 7) = ⟨sitePC initial.rip 7, 3, none, none⟩ := rfl
  have e1 : observe a (instructionAt 8) = ⟨sitePC initial.rip 8, 3, none, none⟩ := rfl
  have e2 : observe b (instructionAt 9) = ⟨sitePC initial.rip 9, 3, none, none⟩ := rfl
  have e3 : observe c (instructionAt 10) = ⟨sitePC initial.rip 10, 3, none, none⟩ := rfl
  have e4 : observe d (instructionAt 11) = ⟨sitePC initial.rip 11, 4, some (context initial, 8), none⟩ := by
    change (⟨d.rip, 4, some (({base := some .r15, disp := 8} : Ea).addr d (d.rip + 4#64), 8), none⟩ : Access) = _
    rw [ptr]
    rfl
  have e5 : observe e (instructionAt 12) = ⟨sitePC initial.rip 12, 5, none, some (scratchWord initial 24, 8)⟩ := by
    change (⟨e.rip, 5, none, some (({base := some .rsp, disp := 24} : Ea).addr e (e.rip + 5#64), 8)⟩ : Access) = _
    rw [addr, at12.here]
  have run := (allocate entry).append (arg0.append (arg1.append (arg2.append (arg3.append (read.append store)))))
  refine ⟨f, ?_, c13, ⟨rfl, rfl, rfl, stored⟩, actual, rfl⟩
  simpa only [e0, e1, e2, e3, e4, e5, prepareObservations, List.append_assoc, List.cons_append, List.nil_append] using run

def limitsObservations (initial : Cpu) : List Access :=
  [⟨sitePC initial.rip 13, 7, some (stateBase initial + 0x808#64, 8), none⟩,
   ⟨sitePC initial.rip 14, 7, some (stateBase initial + 0x810#64, 8), none⟩,
   ⟨sitePC initial.rip 15, 6, none, none⟩]

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1800000 in
theorem limits_exact {g : Grants} {initial s : Cpu} (entry : Entry g initial) (cursor : Cursor initial 13 s)
    (args : Arguments initial s) (state : s.regs.rax = stateBase initial) :
    ∃ t, Replay initial.rip (returnPC initial) s (limitsObservations initial) t ∧
      Cursor initial (if limitsDisabled initial then 72 else 16) t ∧
      Arguments initial t ∧ t.regs.rax = stateBase initial ∧ t.flags.df = s.flags.df := by
  let bucket := stateBase initial + 0x808#64
  let table := stateBase initial + 0x810#64
  have b : ({base := some .rax, disp := 0x808} : Ea).addr s (s.rip + 7#64) = bucket := by
    change s.regs.rax + 0#64 + 0x808#64 = _
    rw [BitVec.add_zero, state]
  obtain ⟨read, at14⟩ := cursor.loadWord (j := 14) entry .rcx {base := some .rax, disp := 0x808}
    bucket 7 (by decide) rfl b rfl rfl
  let a := moveValue s .rcx (s.mem.readSize .q bucket) (sitePC initial.rip 14)
  let v := mergeLimits a table (sitePC initial.rip 15)
  have stateA : a.regs.rax = stateBase initial := state
  have pc : a.rip + 7#64 = sitePC initial.rip 15 := by
    have here : a.rip = sitePC initial.rip 14 := rfl
    rw [here, next_pc _ 14 15 7 (by decide)]
  have effect : step (instructionAt 14) a = v := by
    have localEffect := step_or_reg_op (s := a) (len := 7) .q .rcx false
      (.mem {base := some .rax, disp := 0x810}) at14.live (by decide)
    rw [show instructionAt 14 = ⟨.bin .or .q (.reg .rcx) (.mem {base := some .rax, disp := 0x810}), 7⟩ from rfl,
      localEffect]
    simp only [Cpu.readOperand, pc]
    have full (value : Val) : value &&& 18446744073709551615#64 = value := BitVec.and_allOnes
    simp [v, mergeLimits, Cpu.getReg, Cpu.readMem, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
      Cpu.undefBit, Oracle.draw, Regs.get, Value.trunc, Value.writeView, Size.mask, full, Ea.offset, table, stateA]
  have merged := at14.retireAt entry effect
  have at15 : Cursor initial 15 v := at14.keep rfl rfl rfl rfl
  have first : a.regs.rcx = (policy initial).bucketLimit := by
    change s.mem.readSize .q bucket = _
    simpa [bucket, policy] using policy_word entry cursor.memory (off := 0) (by decide)
  have second : a.mem.readSize .q table = (policy initial).tableLimit := by
    have word := policy_word entry at14.memory (off := 8) (by decide)
    have addr : stateBase initial + 0x808#64 + BitVec.ofNat 64 8 = table := by
      rw [BitVec.add_assoc]
      rfl
    rw [addr] at word
    exact word
  have tested : Cc.e.eval v.flags = limitsDisabled initial := by
    have full (value : Val) : value &&& (18446744073709551615 : Val) = value := BitVec.and_allOnes
    change (Flags.logic .q (a.regs.rcx ||| a.mem.readSize .q table) (a.oracle.bits a.oracle.cursor) a.flags).zf = _
    rw [first, second]
    simp only [Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, Size.mask, limitsDisabled]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, Bool.and_eq_true]
    rw [full]
    exact BitVec.or_eq_zero_iff
  obtain ⟨jump, resume⟩ := at15.branchAt (yes := 72) (no := 16) entry .e 6 237 (limitsDisabled initial)
    tested rfl rfl rfl
  have e0 : observe s (instructionAt 13) = ⟨sitePC initial.rip 13, 7, some (bucket, 8), none⟩ := by
    change (⟨s.rip, 7, some (({base := some .rax, disp := 0x808} : Ea).addr s (s.rip + 7#64), 8), none⟩ : Access) = _
    rw [b, cursor.here]
  have addr : ({base := some .rax, disp := 0x810} : Ea).addr a (a.rip + 7#64) = table := by
    change a.regs.rax + 0#64 + 0x810#64 = _
    rw [BitVec.add_zero, stateA]
  have e1 : observe a (instructionAt 14) = ⟨sitePC initial.rip 14, 7, some (table, 8), none⟩ := by
    change (⟨a.rip, 7, some (({base := some .rax, disp := 0x810} : Ea).addr a (a.rip + 7#64), 8), none⟩ : Access) = _
    rw [addr]
    rfl
  have e2 : observe v (instructionAt 15) = ⟨sitePC initial.rip 15, 6, none, none⟩ := rfl
  have run := read.append (merged.append jump)
  rw [e1] at run
  refine ⟨_, ?_, resume, ⟨args.candidate, args.bucket, args.exclude, args.state⟩, state, rfl⟩
  simpa only [limitsObservations, bucket, table, List.cons_append, List.nil_append] using run

def limitedCandidateObservations (initial : Cpu) : List Access :=
  [⟨sitePC initial.rip 16, 8, some (stateBase initial + 0x828#64, 8), none⟩,
   ⟨sitePC initial.rip 17, 2, none, none⟩]

set_option maxRecDepth 6500 in
theorem limited_candidate_exact {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 16 s) (args : Arguments initial s) (state : s.regs.rax = stateBase initial)
    (limit : (policy initial).limitLAN = true) :
    ∃ t, Replay initial.rip (returnPC initial) s (limitedCandidateObservations initial) t ∧
      Cursor initial 22 t ∧ Arguments initial t ∧ t.flags.df = s.flags.df := by
  let addr := stateBase initial + 0x828#64
  let a := (s.setFlags (Flags.sub .q (s.mem.readSize .q addr) 0 s.flags)).setRip (sitePC initial.rip 17)
  have effective : ({base := some .rax, disp := 0x828} : Ea).addr s (s.rip + 8#64) = addr := by
    change s.regs.rax + 0#64 + 0x828#64 = _
    rw [BitVec.add_zero, state]
  have compare : step (instructionAt 16) s = a := by
    have cmp := step_cmp_mem_imm (s := s) (len := 8) .q {base := some .rax, disp := 0x828} 0 cursor.live rfl
    rw [show instructionAt 16 = ⟨.bin .cmp .q (.mem {base := some .rax, disp := 0x828}) (.imm 0), 8⟩ from rfl, cmp]
    rw [effective, cursor.here, next_pc _ 16 17 8 (by decide)]
    rfl
  have read := cursor.retireAt entry compare
  have at17 : Cursor initial 17 a := cursor.keep rfl rfl rfl rfl
  have tested : Cc.ne.eval a.flags = (policy initial).limitLAN := by
    change (!(Flags.sub .q (s.mem.readSize .q addr) 0 s.flags).zf) = _
    rw [sub_zf_q]
    exact lan_word entry cursor.memory
  obtain ⟨branch, next⟩ := at17.branchAt (yes := 22) (no := 18) entry .ne 2 17 true
    (tested.trans limit) rfl rfl rfl
  have event : observe s (instructionAt 16) = ⟨sitePC initial.rip 16, 8, some (addr, 8), none⟩ := by
    change (⟨s.rip, 8, some (({base := some .rax, disp := 0x828} : Ea).addr s (s.rip + 8#64), 8), none⟩ : Access) = _
    rw [effective, cursor.here]
  have run := read.append branch
  rw [event] at run
  exact ⟨_, by simpa only [limitedCandidateObservations, addr, List.cons_append, List.nil_append] using run,
    next, ⟨args.candidate, args.bucket, args.exclude, args.state⟩, rfl⟩

def finishObservations (initial : Cpu) : List Access :=
  [⟨sitePC initial.rip 73, 4, none, none⟩] ++ popEvents initial 6 ++
    [⟨sitePC initial.rip 80, 1, some (initial.regs.rsp, 8), none⟩]

set_option maxRecDepth 6500 in
theorem finish_exact {g : Grants} {initial s : Cpu} (entry : Entry g initial) (cursor : Cursor initial 73 s) :
    Replay initial.rip (returnPC initial) s (finishObservations initial) (finishState initial s) := by
  let c := afterPop initial s 6
  have position : c.rip = sitePC initial.rip 80 := afterPop_pc _ _ _
  have stackPointer : c.regs.rsp = initial.regs.rsp := by
    change Discv5.Bucket.X86_64.spillAddress initial 0 = _
    simp [Discv5.Bucket.X86_64.spillAddress]
  have mem := afterPop_memory initial s 6
  have live := (afterPop_live initial s 6).trans cursor.live
  have target : Discv5.Bucket.X86_64.continuation c = returnPC initial := by
    change c.mem.readSize .q c.regs.rsp = _
    rw [mem, stackPointer]
    exact caller_return_word entry cursor.memory
  have native : step (instructionAt 80) c = finishState initial s := by
    rw [show instructionAt 80 = ⟨.ret, 1⟩ from rfl,
      Discv5.Bucket.X86_64.return_effect _ live (target.symm ▸ entry.returnCanonical), target, stackPointer]
    rfl
  have returned := retire_caller entry 80 (mem.symm ▸ cursor.loaded entry) live position native
  change Replay initial.rip (returnPC initial) c [⟨c.rip, 1, some (c.regs.rsp, 8), none⟩] (finishState initial s) at returned
  rw [position, stackPointer] at returned
  exact (adjust_execution entry cursor).append ((pops entry cursor 6 (by decide)).append returned)

theorem accept_exact {g : Grants} {initial s : Cpu} (entry : Entry g initial) (cursor : Cursor initial 72 s) :
    ∃ t, Replay initial.rip (returnPC initial) s
      (⟨sitePC initial.rip 72, 5, none, none⟩ :: finishObservations initial) t ∧ t.rip = returnPC initial := by
  let ready := (s.setReg .d .rax 1).setRip (sitePC initial.rip 73)
  have move : step (instructionAt 72) s = ready := by
    rw [show instructionAt 72 = ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ from rfl,
      step_mov_reg_imm .d .rax 1 cursor.live, cursor.here, next_pc _ 72 73 5 (by decide)]
    rfl
  have run := cursor.retireAt entry move
  have at73 : Cursor initial 73 ready := cursor.keep rfl rfl rfl rfl
  change Replay initial.rip (returnPC initial) s [⟨s.rip, 5, none, none⟩] ready at run
  rw [cursor.here] at run
  exact ⟨finishState initial ready, run.append (finish_exact entry at73), rfl⟩

theorem pushTrace_public {a b : Cpu} (same : PublicEq a b) (n : Nat) :
    pushTrace a n = pushTrace b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pushTrace, ih, pushEvent, Discv5.Bucket.X86_64.spillAddress, same.pc, same.sp]

theorem prepareObservations_public {a b : Cpu} (same : PublicEq a b) :
    prepareObservations a = prepareObservations b := by
  simp only [prepareObservations, pushTrace_public same, same.pc, same.context, scratchWord, same.sp]

theorem prepare_public_prefix {ga gb : Grants} {a b af bf : Cpu} {ta tb : List Access}
    (ea : Entry ga a) (eb : Entry gb b) (same : PublicEq a b)
    (ra : Completed a af ta) (rb : Completed b bf tb) :
    ∃ common left right, ta = common ++ left ∧ tb = common ++ right ∧ common.length = 13 := by
  obtain ⟨sa, first, _⟩ := prepare_exact ea
  obtain ⟨sb, second, _⟩ := prepare_exact eb
  obtain ⟨left, ha, _⟩ := Replay.prefix ra.1 ra.2 first
  obtain ⟨right, hb, _⟩ := Replay.prefix rb.1 rb.2 second
  refine ⟨prepareObservations a, left, right, ha, ?_, ?_⟩
  · rw [prepareObservations_public same]; exact hb
  · rfl

theorem limitsObservations_public {a b : Cpu} (same : PublicEq a b) :
    limitsObservations a = limitsObservations b := by
  simp only [limitsObservations, same.pc, same.stateBase]

theorem limits_public_prefix {ga gb : Grants} {a b af bf : Cpu} {ta tb : List Access}
    (ea : Entry ga a) (eb : Entry gb b) (same : PublicEq a b)
    (ra : Completed a af ta) (rb : Completed b bf tb) :
    ∃ common left right, ta = common ++ left ∧ tb = common ++ right ∧ common.length = 16 := by
  obtain ⟨sa, first, atA, argsA, stateA, _⟩ := prepare_exact ea
  obtain ⟨sb, second, atB, argsB, stateB, _⟩ := prepare_exact eb
  obtain ⟨ua, aRun, _⟩ := limits_exact ea atA argsA stateA
  obtain ⟨ub, bRun, _⟩ := limits_exact eb atB argsB stateB
  obtain ⟨left, ha, _⟩ := Replay.prefix ra.1 ra.2 (first.append aRun)
  obtain ⟨right, hb, _⟩ := Replay.prefix rb.1 rb.2 (second.append bRun)
  refine ⟨prepareObservations a ++ limitsObservations a, left, right, ha, ?_, ?_⟩
  · rw [prepareObservations_public same, limitsObservations_public same]; exact hb
  · rfl

theorem popEvents_public {a b : Cpu} (same : PublicEq a b) (n : Nat) :
    popEvents a n = popEvents b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [popEvents, ih, Discv5.Bucket.X86_64.spillAddress, same.pc, same.sp]

theorem finishObservations_public {a b : Cpu} (same : PublicEq a b) :
    finishObservations a = finishObservations b := by
  simp only [finishObservations, popEvents_public same, same.pc, same.sp]

theorem disabled_trace {g : Grants} {initial final : Cpu} {trace : List Access}
    (entry : Entry g initial) (run : Completed initial final trace) (disabled : limitsDisabled initial = true) :
    trace = prepareObservations initial ++ limitsObservations initial ++
      (⟨sitePC initial.rip 72, 5, none, none⟩ :: finishObservations initial) := by
  obtain ⟨s, first, at13, args, state, _⟩ := prepare_exact entry
  obtain ⟨t, second, gate, _⟩ := limits_exact entry at13 args state
  have at72 : Cursor initial 72 t := by simpa only [disabled, if_true] using gate
  obtain ⟨u, last, returned⟩ := accept_exact entry at72
  have full := (first.append second).append last
  exact (run.1.unique run.2 full returned).2

theorem disabled_public_trace {ga gb : Grants} {a b af bf : Cpu} {ta tb : List Access}
    (ea : Entry ga a) (eb : Entry gb b) (same : PublicEq a b)
    (ra : Completed a af ta) (rb : Completed b bf tb) (disabled : limitsDisabled a = true) : ta = tb := by
  have disabledB : limitsDisabled b = true := by
    simpa only [limitsDisabled, ← same.policy] using disabled
  rw [disabled_trace ea ra disabled, disabled_trace eb rb disabledB,
    prepareObservations_public same, limitsObservations_public same, finishObservations_public same, same.pc]

theorem limitedCandidateObservations_public {a b : Cpu} (same : PublicEq a b) :
    limitedCandidateObservations a = limitedCandidateObservations b := by
  simp only [limitedCandidateObservations, same.pc, same.stateBase]

theorem limited_candidate_public_prefix {ga gb : Grants} {a b af bf : Cpu} {ta tb : List Access}
    (ea : Entry ga a) (eb : Entry gb b) (same : PublicEq a b)
    (ra : Completed a af ta) (rb : Completed b bf tb)
    (enabled : limitsDisabled a = false) (limit : (policy a).limitLAN = true) :
    ∃ common left right, ta = common ++ left ∧ tb = common ++ right ∧ common.length = 18 := by
  have enabledB : limitsDisabled b = false := by simpa only [limitsDisabled, ← same.policy] using enabled
  have limitB : (policy b).limitLAN = true := by simpa only [← same.policy] using limit
  obtain ⟨sa, first, atA, argsA, stateA, _⟩ := prepare_exact ea
  obtain ⟨sb, second, atB, argsB, stateB, _⟩ := prepare_exact eb
  obtain ⟨ua, aRun, aGate, aArgs, aState, _⟩ := limits_exact ea atA argsA stateA
  obtain ⟨ub, bRun, bGate, bArgs, bState, _⟩ := limits_exact eb atB argsB stateB
  have a16 : Cursor a 16 ua := by simpa only [enabled, if_false] using aGate
  have b16 : Cursor b 16 ub := by simpa only [enabledB, if_false] using bGate
  obtain ⟨va, aCandidate, _⟩ := limited_candidate_exact ea a16 aArgs aState limit
  obtain ⟨vb, bCandidate, _⟩ := limited_candidate_exact eb b16 bArgs bState limitB
  obtain ⟨left, ha, _⟩ := Replay.prefix ra.1 ra.2 ((first.append aRun).append aCandidate)
  obtain ⟨right, hb, _⟩ := Replay.prefix rb.1 rb.2 ((second.append bRun).append bCandidate)
  refine ⟨(prepareObservations a ++ limitsObservations a) ++ limitedCandidateObservations a, left, right, ha, ?_, ?_⟩
  · rw [prepareObservations_public same, limitsObservations_public same, limitedCandidateObservations_public same]; exact hb
  · rfl

theorem allocation_public_prefix {ga gb : Grants} {a b af bf : Cpu} {ta tb : List Access}
    (ea : Entry ga a) (eb : Entry gb b) (same : PublicEq a b)
    (ra : Completed a af ta) (rb : Completed b bf tb) :
    ∃ common left right, ta = common ++ left ∧ tb = common ++ right ∧ common.length = 7 := by
  obtain ⟨left, ha, _⟩ := Replay.prefix ra.1 ra.2 (allocate ea)
  obtain ⟨right, hb, _⟩ := Replay.prefix rb.1 rb.2 (allocate eb)
  have eq : pushTrace a 6 ++ [⟨sitePC a.rip 6, 4, none, none⟩] =
      pushTrace b 6 ++ [⟨sitePC b.rip 6, 4, none, none⟩] := by
    rw [pushTrace_public same, same.pc]
  refine ⟨_, left, right, ha, ?_, ?_⟩
  · rw [eq]; exact hb
  · rfl

end Discv5.IPFits.X86_64
