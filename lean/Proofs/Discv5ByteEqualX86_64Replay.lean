import Proofs.Discv5ByteEqualX86_64

namespace Discv5.Model.ByteEqual.X86_64

open X86

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

private def instructionAt (site : Fin 14) : Instr := instructions[site.val]!
private def sitePC (base : Val) (site : Fin 14) : Val := base + BitVec.ofNat 64 offsets[site.val]!
private def retire (site : Fin 14) (s : Cpu) : Cpu := step (instructionAt site) s
private def executeSites (sites : List (Fin 14)) (s : Cpu) : Cpu :=
  sites.foldl (fun before site => retire site before) s

/-- Each retirement follows the real instruction pointer and decodes the live bytes
at that site before applying the pinned x86-64 instruction semantics. -/
inductive Replay (base : Val) : Cpu → List (Fin 14) → Cpu → Prop where
  | done (s : Cpu) : Replay base s [] s
  | next {s final : Cpu} {rest : List (Fin 14)} (site : Fin 14)
      (here : s.rip = sitePC base site) (running : s.ms = none)
      (fetched : fetch base s = some (instructionAt site))
      (tail : Replay base (retire site s) rest final) :
      Replay base s (site :: rest) final

theorem Replay.trans {base : Val} {a b c : Cpu} {first second : List (Fin 14)}
    (head : Replay base a first b) (tail : Replay base b second c) :
    Replay base a (first ++ second) c := by
  induction head with
  | done => exact tail
  | next site here running fetched _ ih => exact .next site here running fetched (ih tail)

private structure Cursor (base : Val) (site : Fin 14) (s : Cpu) : Prop where
  image : ImageLoaded base s.mem
  here : s.rip = sitePC base site
  running : s.ms = none

private theorem Cursor.replay {base : Val} {site : Fin 14} {s : Cpu}
    (cursor : Cursor base site s) : Replay base s [site] (retire site s) :=
  .next site cursor.here cursor.running (fetch_instruction cursor.image site cursor.here) (.done _)

private theorem linear_effect (site : Fin 14) (s : Cpu) (running : s.ms = none)
    (linear : site.val ∈ ([0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12] : List Nat)) :
    let next := retire site s
    next.mem = s.mem ∧ next.ms = none ∧ next.rip = s.rip + BitVec.ofNat 64 (instructionAt site).len := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at linear
  rcases linear with r | r | r | r | r | r | r | r | r | r | r <;>
    simp [retire, instructionAt, r, instructions, step, Cpu.stopped, Op.lockIllegal, running,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
      Cpu.setFlags, Cpu.undefBit, Cpu.setRip]

private theorem Cursor.linear {base : Val} {site nextSite : Fin 14} {s : Cpu}
    (cursor : Cursor base site s)
    (linear : site.val ∈ ([0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12] : List Nat))
    (adjacent : offsets[site.val]! + (instructionAt site).len = offsets[nextSite.val]!) :
    Cursor base nextSite (retire site s) := by
  obtain ⟨memory, live, pc⟩ := linear_effect site s cursor.running linear
  refine ⟨memory.symm ▸ cursor.image, ?_, live⟩
  rw [pc, cursor.here, sitePC, sitePC, BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

private def setupSites : List (Fin 14) := [0, 1]
private def roundSites : List (Fin 14) := [2, 3, 4, 5, 6, 7, 8, 9, 10]
private def returnSites : List (Fin 14) := [2, 3, 11, 12, 13]

private def runLoop : Nat → Cpu → Cpu
  | 0, s => executeSites returnSites s
  | n + 1, s => runLoop n (executeSites roundSites s)

private theorem schedules_agree (s : Cpu) :
    runLoop s.regs.rdx.toNat (executeSites setupSites s) = executeCall s := by
  unfold executeCall
  conv =>
    rhs
    arg 2
    change executeSites setupSites s
  generalize s.regs.rdx.toNat = n
  generalize executeSites setupSites s = start
  induction n generalizing start with
  | zero => rfl
  | succ n ih => exact ih (executeSites roundSites start)

private theorem replay_setup {base : Val} {s : Cpu} (start : Cursor base 0 s) :
    Replay base s setupSites (executeSites setupSites s) ∧
      Cursor base 2 (executeSites setupSites s) ∧
      (executeSites setupSites s).regs.rdx = s.regs.rdx := by
  let next := start.linear (nextSite := 1) (by decide) (by decide)
  have result := setup_effect s start.running
  obtain ⟨regs, _, _, _⟩ := result
  refine ⟨start.replay.trans next.replay, next.linear (by decide) (by decide), ?_⟩
  have unchanged := congrArg Regs.rdx regs
  exact unchanged

private theorem guard_cursor {base : Val} {s : Cpu}
    (start : Cursor base 2 s) (exitCanonical : canonical (base + 29#64) = true) :
    let next := executeSites [2, 3] s
    Cursor base (if s.regs.rdx = 0#64 then 11 else 4) next := by
  have atHead : s.rip = base + 5#64 := start.here
  have target : canonical (s.rip + 24#64) = true := by
    rw [atHead, BitVec.add_assoc]
    exact exitCanonical
  obtain ⟨_, memory, live, pc⟩ := guard_effect s start.running target
  change Cursor base _ (executeSites [2, 3] s)
  refine ⟨memory.symm ▸ start.image, ?_, live⟩
  change (executeSites [2, 3] s).rip = _
  change (executeSites [2, 3] s).rip = _ at pc
  rw [pc, atHead]
  by_cases empty : s.regs.rdx = 0#64
  · rw [if_pos empty, if_pos empty, BitVec.add_assoc]
    rfl
  · rw [if_neg empty, if_neg empty, BitVec.add_assoc]
    rfl

private theorem guard_replay {base : Val} {s : Cpu} (start : Cursor base 2 s) :
    Replay base s [2, 3] (executeSites [2, 3] s) := by
  let tested := start.linear (nextSite := 3) (by decide) (by decide)
  exact start.replay.trans tested.replay

private theorem replay_round {base : Val} {s : Cpu} (start : Cursor base 2 s)
    (nonempty : s.regs.rdx ≠ 0#64) (loopCanonical : canonical (base + 5#64) = true)
    (exitCanonical : canonical (base + 29#64) = true) :
    let final := executeSites roundSites s
    Replay base s roundSites final ∧ Cursor base 2 final ∧ final.regs.rdx = s.regs.rdx - 1#64 := by
  let gate := executeSites [2, 3] s
  let loaded := executeSites [4, 5] gate
  let advanced := executeSites [6, 7, 8, 9] loaded
  have left : Cursor base 4 gate := by
    have checked := guard_cursor start exitCanonical
    rwa [if_neg nonempty] at checked
  let right := left.linear (nextSite := 5) (by decide) (by decide)
  let combine := right.linear (nextSite := 6) (by decide) (by decide)
  let advanceLeft := combine.linear (nextSite := 7) (by decide) (by decide)
  let advanceRight := advanceLeft.linear (nextSite := 8) (by decide) (by decide)
  let decrease := advanceRight.linear (nextSite := 9) (by decide) (by decide)
  let back := decrease.linear (nextSite := 10) (by decide) (by decide)
  have backPC : advanced.rip = base + 27#64 := back.here
  have backTarget : advanced.rip - 22#64 = base + 5#64 := by
    rw [backPC, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have backLive : advanced.ms = none := back.running
  have backImage : ImageLoaded base advanced.mem := back.image
  obtain ⟨backRegs, backIP, backMem, live⟩ :=
    back_effect advanced backLive (backTarget.symm ▸ loopCanonical)
  have atHead : s.rip = base + 5#64 := start.here
  have target : canonical (s.rip + 24#64) = true := by
    rw [atHead, BitVec.add_assoc]
    exact exitCanonical
  have gateRegs : gate.regs = s.regs := (guard_effect s start.running target).1
  have gateLive : gate.ms = none := left.running
  have loadRegs := (byte_loads_effect gate gateLive).1
  have loadLive : loaded.ms = none := combine.running
  have advanceRegs := (accumulate_and_advance_effect loaded loadLive).1
  refine ⟨(guard_replay start).trans
      (left.replay.trans (right.replay.trans (combine.replay.trans (advanceLeft.replay.trans
        (advanceRight.replay.trans (decrease.replay.trans back.replay)))))),
    ⟨backMem.symm ▸ backImage, backIP.trans backTarget, live⟩, ?_⟩
  change (retire 10 advanced).regs.rdx = _
  change (retire 10 advanced).regs = _ at backRegs
  change (executeSites [6, 7, 8, 9] loaded).regs = _ at advanceRegs
  change (executeSites [4, 5] gate).regs = _ at loadRegs
  rw [backRegs]
  change (executeSites [6, 7, 8, 9] loaded).regs.rdx = _
  rw [advanceRegs]
  change (executeSites [4, 5] gate).regs.rdx - 1#64 = _
  rw [loadRegs]
  change gate.regs.rdx - 1#64 = _
  rw [gateRegs]

private theorem replay_return {base : Val} {s : Cpu} (start : Cursor base 2 s)
    (empty : s.regs.rdx = 0#64) (exitCanonical : canonical (base + 29#64) = true) :
    Replay base s returnSites (executeSites returnSites s) := by
  have test : Cursor base 11 (executeSites [2, 3] s) := by
    have checked := guard_cursor start exitCanonical
    rwa [if_pos empty] at checked
  let select := test.linear (nextSite := 12) (by decide) (by decide)
  let ret := select.linear (nextSite := 13) (by decide) (by decide)
  exact (guard_replay start).trans (test.replay.trans (select.replay.trans ret.replay))

private def loopSites : Nat → List (Fin 14)
  | 0 => returnSites
  | n + 1 => roundSites ++ loopSites n

/-- The instruction sites visited by a complete call with the supplied public byte count. -/
def callSites (count : Nat) : List (Fin 14) := setupSites ++ loopSites count

theorem callSites_length (count : Nat) : (callSites count).length = 9 * count + 7 := by
  have loopLength (n : Nat) : (loopSites n).length = 9 * n + 5 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [loopSites, roundSites, ih] <;> omega
  simp [callSites, setupSites, loopLength]

private theorem replay_loop {base : Val} {s : Cpu} (count : Nat) (start : Cursor base 2 s)
    (counter : s.regs.rdx.toNat = count) (loopCanonical : canonical (base + 5#64) = true)
    (exitCanonical : canonical (base + 29#64) = true) :
    Replay base s (loopSites count) (runLoop count s) := by
  induction count generalizing s with
  | zero =>
    have empty : s.regs.rdx = 0#64 := BitVec.eq_of_toNat_eq counter
    exact replay_return start empty exitCanonical
  | succ n ih =>
    have nonempty : s.regs.rdx ≠ 0#64 := by
      intro zero
      rw [zero] at counter
      exact Nat.succ_ne_zero n counter.symm
    obtain ⟨round, next, decremented⟩ := replay_round start nonempty loopCanonical exitCanonical
    have smaller : (executeSites roundSites s).regs.rdx.toNat = n := by
      rw [decremented, BitVec.toNat_sub_of_le]
      · simp [counter]
      · simp [BitVec.le_def, counter]
    exact round.trans (ih next smaller)

/-- Whole-call fetched x86-64 replay, with a site trace of exactly `9 * count + 7`
retirements. Memory permissions and hardware timing remain outside the pinned model. -/
theorem replay (initial : Cpu) (loaded : ImageLoaded initial.rip initial.mem)
    (running : initial.ms = none)
    (loopCanonical : canonical (initial.rip + 5#64) = true)
    (exitCanonical : canonical (initial.rip + 29#64) = true) :
    Replay initial.rip initial (callSites initial.regs.rdx.toNat) (executeCall initial) := by
  have start : Cursor initial.rip 0 initial := ⟨loaded, by simp [sitePC, offsets], running⟩
  obtain ⟨setup, head, unchanged⟩ := replay_setup start
  have count := congrArg BitVec.toNat unchanged
  have loop := replay_loop _ head count loopCanonical exitCanonical
  rw [← schedules_agree]
  exact setup.trans loop

/-- The fetched call returns the reference value, consumes its one caller stack
word, leaves memory unchanged, and preserves the SysV nonvolatile GPRs. -/
theorem replay_returns (initial : Cpu) (loaded : ImageLoaded initial.rip initial.mem)
    (running : initial.ms = none)
    (loopCanonical : canonical (initial.rip + 5#64) = true)
    (exitCanonical : canonical (initial.rip + 29#64) = true)
    (returnCanonical : canonical (initial.mem.readSize .q initial.regs.rsp) = true) :
    let count := initial.regs.rdx.toNat
    let final := executeCall initial
    Replay initial.rip initial (callSites count) final ∧
      (callSites count).length = 9 * count + 7 ∧
      final.regs.rax = Reference.byteEqual
        (fun i => initial.mem.read (initial.regs.rdi + BitVec.ofNat 64 i))
        (fun i => initial.mem.read (initial.regs.rsi + BitVec.ofNat 64 i)) count ∧
      final.rip = initial.mem.readSize .q initial.regs.rsp ∧
      final.regs.rsp = initial.regs.rsp + 8 ∧ final.mem = initial.mem ∧ final.ms = none ∧
      final.regs.rbx = initial.regs.rbx ∧ final.regs.rbp = initial.regs.rbp ∧
      final.regs.r12 = initial.regs.r12 ∧ final.regs.r13 = initial.regs.r13 ∧
      final.regs.r14 = initial.regs.r14 ∧ final.regs.r15 = initial.regs.r15 := by
  obtain ⟨result, returned, stack, memory, live, frame⟩ :=
    executeCall_effect initial running loopCanonical exitCanonical returnCanonical
  have rbx := congrArg Regs.rbx frame
  have rbp := congrArg Regs.rbp frame
  have r12 := congrArg Regs.r12 frame
  have r13 := congrArg Regs.r13 frame
  have r14 := congrArg Regs.r14 frame
  have r15 := congrArg Regs.r15 frame
  exact ⟨replay initial loaded running loopCanonical exitCanonical, callSites_length _,
    result, returned, stack, memory, live, rbx, rbp, r12, r13, r14, r15⟩

private theorem instructionAt_injective :
    ∀ a b : Fin 14, instructionAt a = instructionAt b → a = b := by
  decide +kernel

/-- A completed replay at a caller address outside the leaf determines a unique
final processor state and a unique instruction-site trace. -/
theorem Replay.completed_unique {base returnPC : Val}
    {initial final other : Cpu} {trace otherTrace : List (Fin 14)}
    (outside : ∀ site : Fin 14, returnPC ≠ sitePC base site)
    (first : Replay base initial trace final) (firstReturns : final.rip = returnPC)
    (second : Replay base initial otherTrace other) (secondReturns : other.rip = returnPC) :
    trace = otherTrace ∧ final = other := by
  induction first generalizing otherTrace other with
  | done s =>
    cases second with
    | done => exact ⟨rfl, rfl⟩
    | next site here => exact False.elim (outside site (firstReturns.symm.trans here))
  | @next initial final trace site here running fetched tail ih =>
    cases second with
    | done => exact False.elim (outside site (secondReturns.symm.trans here))
    | next otherSite _ _ otherFetch otherTail =>
      have sameSite := instructionAt_injective site otherSite (Option.some.inj (fetched.symm.trans otherFetch))
      subst otherSite
      obtain ⟨sameTrace, sameFinish⟩ := ih firstReturns otherTail secondReturns
      exact ⟨congrArg (List.cons site) sameTrace, sameFinish⟩

end Discv5.Model.ByteEqual.X86_64
