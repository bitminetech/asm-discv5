import Proofs.Discv5ByteEqualARM64

namespace Discv5.Model.ByteEqual.ARM64

open Arm64

/-- The fetched PC and the effective address of a byte read, when there is one. -/
abbrev Observation := BitVec 64 × Option (BitVec 64)

/-- The loaded instruction determines its observation from the pre-instruction state. -/
def observe (instruction : Instr) (state : State) : Observation :=
  (state.pc, match instruction with
    | .ldr .W32 .B8 false _ address => some (evalAddrMode state address).1
    | _ => none)

/-- The execution relation records observations only for fetched instructions in the leaf. -/
inductive Replay (base : BitVec 64) : State → List Observation → State → Prop where
  | done (s : State) : Replay base s [] s
  | next {s final : State} {rest : List Observation} (site : Fin 11)
      (here : s.pc = base + BitVec.ofNat 64 (4 * site.val))
      (running : s.status = .Running)
      (fetched : (program base).fetchMem s.mem s.pc = some instructions[site.val]!)
      (tail : Replay base ((program base).evalInst instructions[site.val]! s) rest final) :
      Replay base s (observe instructions[site.val]! s :: rest) final

theorem Replay.trans {base : BitVec 64} {a b c : State} {first second : List Observation}
    (head : Replay base a first b) (tail : Replay base b second c) :
    Replay base a (first ++ second) c := by
  induction head with
  | done => exact tail
  | next site here running fetched _ ih =>
    exact .next site here running fetched (ih tail)

theorem Replay.steps {base : BitVec 64} {s final : State} {trace : List Observation}
    (run : Replay base s trace final) : Steps (program base) s final := by
  induction run with
  | done => exact .refl _
  | next _ _ running fetched _ ih => exact .step (.exec running fetched) ih

private def stepAt (base : BitVec 64) (site : Fin 11) (state : State) : State :=
  (program base).evalInst instructions[site.val]! state

private theorem replayAt {base : BitVec 64} {s : State} (site : Fin 11)
    (image : ImageLoaded base s.mem) (running : s.status = .Running)
    (here : s.pc = base + BitVec.ofNat 64 (4 * site.val)) :
    Replay base s [observe instructions[site.val]! s] (stepAt base site s) := by
  exact .next site here running (here.symm ▸ fetch_instruction image site.val site.isLt) (.done _)

private def roundTrace (base left right : BitVec 64) : List Observation :=
  [(base + 4, none), (base + 8, some left), (base + 12, some right),
   (base + 16, none), (base + 20, none), (base + 24, none), (base + 28, none)]

private def returnTrace (base : BitVec 64) : List Observation :=
  [(base + 4, none), (base + 32, none), (base + 36, none), (base + 40, none)]

private theorem readHead {memory : Memory} {address : BitVec 64} {n : Nat}
    (valid : readable memory address (n + 1)) : memory.canRead address 1 = true := by
  simpa using valid 0 (by omega)

private theorem addressNext (base : BitVec 64) (i : Nat) :
    base + 1#64 + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (i + 1) := by
  rw [Nat.add_comm, BitVec.ofNat_add, BitVec.add_assoc]

private theorem readTail {memory : Memory} {address : BitVec 64} {n : Nat}
    (valid : readable memory address (n + 1)) : readable memory (address + 1#64) n := by
  intro i bound
  rw [addressNext]
  exact valid (i + 1) (by omega)

private theorem setupReplay {base : BitVec 64} {s : State}
    (image : ImageLoaded base s.mem) (running : s.status = .Running) (here : s.pc = base) :
    Replay base s [(base, none)] (execute [setup] s) := by
  obtain run := replayAt 0 image running (by simpa using here)
  change Replay base s [(s.pc, none)] (execute [setup] s) at run
  rwa [here] at run

private theorem returnReplay {base : BitVec 64} {s : State}
    (image : ImageLoaded base s.mem) (running : s.status = .Running)
    (here : s.pc = base + 4#64) (empty : s.readReg64 (.gpr 2) = 0) :
    Replay base s (returnTrace base) (execute (guard :: finish) s) := by
  let branch := stepAt base 1 s
  let cmp := stepAt base 8 branch
  let cset := stepAt base 9 cmp
  let ret := stepAt base 10 cset
  have branchEq : branch = s.setPC (base + 32#64) := by
    change execute [guard] s = _
    rw [guard_effect, if_pos empty, here, BitVec.add_assoc]
    rfl
  have branchMem : branch.mem = s.mem := by rw [branchEq]; rfl
  have branchStatus : branch.status = .Running := by rw [branchEq]; exact running
  have branchPC : branch.pc = base + 32#64 := by rw [branchEq]; rfl
  have cmpMem : cmp.mem = branch.mem := rfl
  have cmpStatus : cmp.status = .Running := branchStatus
  have cmpPC : cmp.pc = base + 36#64 := by
    change branch.pc + 4#64 = _
    rw [branchPC, BitVec.add_assoc]
    rfl
  have csetMem : cset.mem = cmp.mem := rfl
  have csetStatus : cset.status = .Running := cmpStatus
  have csetPC : cset.pc = base + 40#64 := by
    change cmp.pc + 4#64 = _
    rw [cmpPC, BitVec.add_assoc]
    rfl
  have guardRun := replayAt 1 image running here
  have cmpRun := replayAt 8 (branchMem.symm ▸ image) branchStatus branchPC
  have csetRun := replayAt 9 ((cmpMem.trans branchMem).symm ▸ image) cmpStatus cmpPC
  have retRun := replayAt 10 ((csetMem.trans (cmpMem.trans branchMem)).symm ▸ image) csetStatus csetPC
  change Replay base s [(s.pc, none)] branch at guardRun
  change Replay base branch [(branch.pc, none)] cmp at cmpRun
  change Replay base cmp [(cmp.pc, none)] cset at csetRun
  change Replay base cset [(cset.pc, none)] ret at retRun
  rw [here] at guardRun
  rw [branchPC] at cmpRun
  rw [cmpPC] at csetRun
  rw [csetPC] at retRun
  exact guardRun.trans (cmpRun.trans (csetRun.trans retRun))

private theorem leftLoad (base : BitVec 64) (s : State)
    (legal : s.mem.canRead (s.regs.read 0#5) 1 = true) :
    let advanced := s.writeReg64 (.gpr 0) (s.regs.read 0#5 + 1)
    stepAt base 2 s =
      (advanced.writeReg64 (.gpr 3) ((s.mem.read8 (s.regs.read 0#5)).zeroExtend 64)).advancePC := by
  change execLdr .W32 .B8 false (.gpr 3) (.PostIndex (.gpr 0) 1) s = _
  simp [execLdr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    MemWidth.bytes, State.readReg64, State.writeReg, Memory.readSized, legal]

private theorem rightLoad (base : BitVec 64) (s : State)
    (legal : s.mem.canRead (s.regs.read 1#5) 1 = true) :
    let advanced := s.writeReg64 (.gpr 1) (s.regs.read 1#5 + 1)
    stepAt base 3 s =
      (advanced.writeReg64 (.gpr 5) ((s.mem.read8 (s.regs.read 1#5)).zeroExtend 64)).advancePC := by
  change execLdr .W32 .B8 false (.gpr 5) (.PostIndex (.gpr 1) 1) s = _
  simp [execLdr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    MemWidth.bytes, State.readReg64, State.writeReg, Memory.readSized, legal]

private theorem pcAdvance (base pc offset : BitVec 64) (here : pc = base + offset) :
    pc + 4#64 = base + (offset + 4#64) := by
  rw [here, BitVec.add_assoc]

private theorem roundReplay {base : BitVec 64} {s : State}
    (image : ImageLoaded base s.mem) (running : s.status = .Running)
    (here : s.pc = base + 4#64) (nonempty : s.readReg64 (.gpr 2) ≠ 0)
    (readA : s.mem.canRead (s.regs.read 0#5) 1 = true)
    (readB : s.mem.canRead (s.regs.read 1#5) 1 = true) :
    Replay base s (roundTrace base (s.regs.read 0#5) (s.regs.read 1#5))
      (execute (guard :: body) s) := by
  let checked := stepAt base 1 s
  let loadA := stepAt base 2 checked
  let loadB := stepAt base 3 loadA
  let combined := stepAt base 4 loadB
  let accumulated := stepAt base 5 combined
  let decremented := stepAt base 6 accumulated
  let branched := stepAt base 7 decremented
  have checkEq : checked = s.advancePC := by
    change execute [guard] s = _
    rw [guard_effect, if_neg nonempty]
  have checkPC : checked.pc = base + 8#64 := by
    rw [checkEq]
    exact pcAdvance base s.pc 4#64 here
  have checkMem : checked.mem = s.mem := by rw [checkEq]; rfl
  have checkStatus : checked.status = .Running := by rw [checkEq]; exact running
  have checkLeft : checked.regs.read 0#5 = s.regs.read 0#5 := by rw [checkEq]; rfl
  have loadAEq := leftLoad base checked (by rwa [checkMem, checkLeft])
  have loadAMem : loadA.mem = s.mem := by rw [show loadA = _ from loadAEq]; exact checkMem
  have loadAStatus : loadA.status = .Running := by rw [show loadA = _ from loadAEq]; exact checkStatus
  have loadAPC : loadA.pc = base + 12#64 := by
    rw [show loadA = _ from loadAEq]
    exact pcAdvance base checked.pc 8#64 checkPC
  have loadARight : loadA.regs.read 1#5 = s.regs.read 1#5 := by
    rw [show loadA = _ from loadAEq, checkEq]
    rfl
  have loadBEq := rightLoad base loadA (by rwa [loadAMem, loadARight])
  have loadBMem : loadB.mem = s.mem := by rw [show loadB = _ from loadBEq]; exact loadAMem
  have loadBStatus : loadB.status = .Running := by rw [show loadB = _ from loadBEq]; exact loadAStatus
  have loadBPC : loadB.pc = base + 16#64 := by
    rw [show loadB = _ from loadBEq]
    exact pcAdvance base loadA.pc 12#64 loadAPC
  have combinedMem : combined.mem = s.mem := loadBMem
  have combinedStatus : combined.status = .Running := loadBStatus
  have combinedPC : combined.pc = base + 20#64 := pcAdvance base loadB.pc 16#64 loadBPC
  have accumulatedMem : accumulated.mem = s.mem := combinedMem
  have accumulatedStatus : accumulated.status = .Running := combinedStatus
  have accumulatedPC : accumulated.pc = base + 24#64 := pcAdvance base combined.pc 20#64 combinedPC
  have decrementedMem : decremented.mem = s.mem := accumulatedMem
  have decrementedStatus : decremented.status = .Running := accumulatedStatus
  have decrementedPC : decremented.pc = base + 28#64 :=
    pcAdvance base accumulated.pc 24#64 accumulatedPC
  have r1 := replayAt 1 image running here
  have r2 := replayAt 2 (checkMem.symm ▸ image) checkStatus checkPC
  have r3 := replayAt 3 (loadAMem.symm ▸ image) loadAStatus loadAPC
  have r4 := replayAt 4 (loadBMem.symm ▸ image) loadBStatus loadBPC
  have r5 := replayAt 5 (combinedMem.symm ▸ image) combinedStatus combinedPC
  have r6 := replayAt 6 (accumulatedMem.symm ▸ image) accumulatedStatus accumulatedPC
  have r7 := replayAt 7 (decrementedMem.symm ▸ image) decrementedStatus decrementedPC
  change Replay base s [(s.pc, none)] checked at r1
  change Replay base checked [(checked.pc, some (checked.regs.read 0#5))] loadA at r2
  change Replay base loadA [(loadA.pc, some (loadA.regs.read 1#5))] loadB at r3
  change Replay base loadB [(loadB.pc, none)] combined at r4
  change Replay base combined [(combined.pc, none)] accumulated at r5
  change Replay base accumulated [(accumulated.pc, none)] decremented at r6
  change Replay base decremented [(decremented.pc, none)] branched at r7
  rw [here] at r1
  rw [checkPC, checkLeft] at r2
  rw [loadAPC, loadARight] at r3
  rw [loadBPC] at r4
  rw [combinedPC] at r5
  rw [accumulatedPC] at r6
  rw [decrementedPC] at r7
  exact r1.trans (r2.trans (r3.trans (r4.trans (r5.trans (r6.trans r7)))))

private def loopTrace (base left right : BitVec 64) : Nat → List Observation
  | 0 => returnTrace base
  | n + 1 => roundTrace base left right ++ loopTrace base (left + 1) (right + 1) n

/-- The complete expected architecture-level trace is determined by the loaded entry,
input addresses and public length. -/
def callTrace (base left right : BitVec 64) (count : Nat) : List Observation :=
  (base, none) :: loopTrace base left right count

theorem callTrace_length (base left right : BitVec 64) (count : Nat) :
    (callTrace base left right count).length = 7 * count + 5 := by
  have loopLength (a b : BitVec 64) (n : Nat) :
      (loopTrace base a b n).length = 7 * n + 4 := by
    induction n generalizing a b with
    | zero => rfl
    | succ n ih =>
      simp [loopTrace, roundTrace, ih] <;> omega
  simp [callTrace, loopLength]

/-- Flags and the six argument/temporary registers may change. All other modeled
state apart from the instruction pointer is preserved. -/
private def ambient (s : State) : State :=
  { s with regs := RegFile.empty, pc := 0, pstate := default }

structure Preserves (initial final : State) : Prop where
  ambientEq : ambient final = ambient initial
  registers : ∀ i : BitVec 5, i ≠ 0#5 → i ≠ 1#5 → i ≠ 2#5 → i ≠ 3#5 →
    i ≠ 4#5 → i ≠ 5#5 → final.regs.read i = initial.regs.read i

theorem Preserves.trans {a b c : State} (first : Preserves a b) (second : Preserves b c) :
    Preserves a c :=
  ⟨second.ambientEq.trans first.ambientEq, fun i h0 h1 h2 h3 h4 h5 =>
    (second.registers i h0 h1 h2 h3 h4 h5).trans (first.registers i h0 h1 h2 h3 h4 h5)⟩

theorem Preserves.memory {a b : State} (h : Preserves a b) : b.mem = a.mem := by
  have kept := congrArg State.mem h.ambientEq
  exact kept

theorem Preserves.status {a b : State} (h : Preserves a b) : b.status = a.status := by
  have kept := congrArg State.status h.ambientEq
  exact kept

theorem Preserves.stack {a b : State} (h : Preserves a b) : b.sp = a.sp := by
  have kept := congrArg State.sp h.ambientEq
  exact kept

set_option maxHeartbeats 1500000 in
private theorem returnPreserves (s : State) (empty : s.readReg64 (.gpr 2) = 0) :
    Preserves s (execute (guard :: finish) s) := by
  change Preserves s (execute finish (execute [guard] s))
  rw [guard_effect, if_pos empty]
  refine ⟨rfl, ?_⟩
  intro register h0 _ _ _ _ _
  simp [finish, execute, execInstWithSvc, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.setPState, State.advancePC, State.setPC, RegFile.write, RegFile.read,
    evalAddSub, h0]

private theorem executeAfterGuard (block : List Instr) (s : State) :
    execute (guard :: block) s = execute block (execute [guard] s) := rfl

set_option maxHeartbeats 1500000 in
private theorem loopReplay (base : BitVec 64) (s : State) (n : Nat)
    (image : ImageLoaded base s.mem) (running : s.status = .Running)
    (here : s.pc = base + 4#64) (counter : (s.regs.read 2#5).toNat = n)
    (readA : readable s.mem (s.regs.read 0#5) n)
    (readB : readable s.mem (s.regs.read 1#5) n) :
    Replay base s (loopTrace base (s.regs.read 0#5) (s.regs.read 1#5) n) (executeLoop n s) ∧
      Preserves s (executeLoop n s) := by
  induction n generalizing s with
  | zero =>
    have empty : s.readReg64 (.gpr 2) = 0 := BitVec.eq_of_toNat_eq counter
    exact ⟨returnReplay image running here empty, returnPreserves s empty⟩
  | succ n ih =>
    have nonempty : s.readReg64 (.gpr 2) ≠ 0 := by
      intro zero
      have countZero := congrArg BitVec.toNat zero
      change (s.regs.read 2#5).toNat = 0 at countZero
      omega
    let next := execute (guard :: body) s
    have nextEq : next = execute body s.advancePC := by
      rw [show next = execute (guard :: body) s from rfl, executeAfterGuard,
        guard_effect, if_neg nonempty]
    have effects := body_effect s.advancePC (readHead readA) (readHead readB)
    have frame : Preserves s next := by
      rw [nextEq, effects]
      refine ⟨rfl, ?_⟩
      intro i h0 h1 h2 h3 h4 h5
      simp [State.advancePC, RegFile.write, RegFile.read, h0, h1, h2, h3, h4, h5]
    have nextPC : next.pc = base + 4#64 := by
      rw [nextEq, effects]
      change (s.pc + 4#64) - 4#64 = _
      rw [BitVec.add_sub_cancel]
      exact here
    have nextCount : (next.regs.read 2#5).toNat = n := by
      rw [nextEq, effects]
      change (s.regs.read 2#5 - 1#64).toNat = n
      rw [BitVec.toNat_sub_of_le]
      · simp [counter]
      · simp [BitVec.le_def, counter]
    have nextA : next.regs.read 0#5 = s.regs.read 0#5 + 1#64 := by rw [nextEq, effects]; rfl
    have nextB : next.regs.read 1#5 = s.regs.read 1#5 + 1#64 := by rw [nextEq, effects]; rfl
    have tailA : readable next.mem (next.regs.read 0#5) n := by
      rw [frame.memory, nextA]
      exact readTail readA
    have tailB : readable next.mem (next.regs.read 1#5) n := by
      rw [frame.memory, nextB]
      exact readTail readB
    have round := roundReplay image running here nonempty (readHead readA) (readHead readB)
    obtain ⟨tail, rest⟩ := ih next (frame.memory.symm ▸ image) (frame.status.trans running)
      nextPC nextCount tailA tailB
    rw [nextA, nextB] at tail
    exact ⟨round.trans tail, frame.trans rest⟩

/-- Bounded fetched execution of the ARM64 byte comparator over arbitrary readable inputs. -/
theorem replay (initial : State)
    (image : ImageLoaded initial.pc initial.mem) (running : initial.status = .Running)
    (readA : readable initial.mem (initial.regs.read 0#5) (initial.regs.read 2#5).toNat)
    (readB : readable initial.mem (initial.regs.read 1#5) (initial.regs.read 2#5).toNat) :
    let count := (initial.regs.read 2#5).toNat
    let final := executeCall initial
    Replay initial.pc initial
      (callTrace initial.pc (initial.regs.read 0#5) (initial.regs.read 1#5) count) final ∧
      final.regs.read 0#5 = Reference.byteEqual
        (fun i => initial.mem.read8 (initial.regs.read 0#5 + BitVec.ofNat 64 i))
        (fun i => initial.mem.read8 (initial.regs.read 1#5 + BitVec.ofNat 64 i)) count ∧
      final.pc = initial.regs.read 30#5 ∧ Preserves initial final := by
  let start := execute [setup] initial
  have first := setupReplay image running rfl
  have frame : Preserves initial start := by
    change Preserves initial (execute [setup] initial)
    rw [setup_effect]
    refine ⟨rfl, ?_⟩
    intro i _ _ _ _ h4 _
    simp [State.advancePC, State.writeReg64, RegFile.read, RegFile.write, h4]
  have headPC : start.pc = initial.pc + 4#64 := by
    change (execute [setup] initial).pc = _
    rw [setup_effect]
    rfl
  have count : (start.regs.read 2#5).toNat = (initial.regs.read 2#5).toNat := rfl
  obtain ⟨tail, rest⟩ := loopReplay initial.pc start _ (frame.memory.symm ▸ image)
    (frame.status.trans running) headPC count readA readB
  obtain ⟨result, returned, _, _, _⟩ := executeCall_effect initial readA readB
  exact ⟨first.trans tail, result, returned, frame.trans rest⟩

private theorem loopTrace_reads (base left right : BitVec 64) (count : Nat) :
    (loopTrace base left right count).filterMap Prod.snd = (List.range count).flatMap
      (fun i => [left + BitVec.ofNat 64 i, right + BitVec.ofNat 64 i]) := by
  induction count generalizing left right with
  | zero => rfl
  | succ n ih =>
    simp [loopTrace, roundTrace, ih, List.range_succ_eq_map, List.flatMap_map, addressNext]

theorem callTrace_reads (base left right : BitVec 64) (count : Nat) :
    (callTrace base left right count).filterMap Prod.snd = (List.range count).flatMap
      (fun i => [left + BitVec.ofNat 64 i, right + BitVec.ofNat 64 i]) :=
  loopTrace_reads base left right count

theorem callTrace_read_footprint (base left right address : BitVec 64) (count : Nat) :
    address ∈ (callTrace base left right count).filterMap Prod.snd ↔
      ∃ i, i < count ∧ (address = left + BitVec.ofNat 64 i ∨ address = right + BitVec.ofNat 64 i) := by
  simp [callTrace_reads, List.mem_flatMap]

/-- At a valid return address outside the leaf, every completed fetched replay has
the same observations and final state. -/
theorem Replay.completed_unique {base returnPC : BitVec 64}
    {initial final other : State} {trace otherTrace : List Observation}
    (outside : ∀ site : Fin 11, returnPC ≠ base + BitVec.ofNat 64 (4 * site.val))
    (first : Replay base initial trace final) (firstReturns : final.pc = returnPC)
    (second : Replay base initial otherTrace other) (secondReturns : other.pc = returnPC) :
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
      have instructionEq := Option.some.inj (fetched.symm.trans otherFetch)
      have sameStart :
          (program base).evalInst instructions[site.val]! initial =
            (program base).evalInst instructions[otherSite.val]! initial :=
        congrArg (fun instruction => (program base).evalInst instruction initial) instructionEq
      obtain ⟨sameTrace, sameFinish⟩ := ih firstReturns (sameStart.symm ▸ otherTail) secondReturns
      exact ⟨by rw [instructionEq, sameTrace], sameFinish⟩

theorem Replay.stepsUntil {base returnPC : BitVec 64}
    {initial final : State} {trace : List Observation}
    (outside : ∀ site : Fin 11, returnPC ≠ base + BitVec.ofNat 64 (4 * site.val))
    (run : Replay base initial trace final) :
    StepsUntil (program base) (fun s => s.pc = returnPC) initial final := by
  induction run with
  | done => exact .refl _
  | next site here running fetched _ ih =>
    exact .step (fun stopped => outside site (stopped.symm.trans here)) (.exec running fetched) ih

/-- Any completed ARM64 replay from a valid entry returns the reference value and
exhibits the exact trace determined by the public entry, pointers and count. -/
theorem completedReplay_correct (initial final : State) (trace : List Observation)
    (image : ImageLoaded initial.pc initial.mem) (running : initial.status = .Running)
    (readA : readable initial.mem (initial.regs.read 0#5) (initial.regs.read 2#5).toNat)
    (readB : readable initial.mem (initial.regs.read 1#5) (initial.regs.read 2#5).toNat)
    (outside : ∀ site : Fin 11, initial.regs.read 30#5 ≠
      initial.pc + BitVec.ofNat 64 (4 * site.val))
    (run : Replay initial.pc initial trace final) (returned : final.pc = initial.regs.read 30#5) :
    let count := (initial.regs.read 2#5).toNat
    trace = callTrace initial.pc (initial.regs.read 0#5) (initial.regs.read 1#5) count ∧
      trace.length = 7 * count + 5 ∧
      final.regs.read 0#5 = Reference.byteEqual
        (fun i => initial.mem.read8 (initial.regs.read 0#5 + BitVec.ofNat 64 i))
        (fun i => initial.mem.read8 (initial.regs.read 1#5 + BitVec.ofNat 64 i)) count ∧
      Preserves initial final := by
  obtain ⟨expected, result, expectedPC, kept⟩ := replay initial image running readA readB
  obtain ⟨sameTrace, sameFinal⟩ := run.completed_unique outside returned expected expectedPC
  dsimp only
  rw [sameFinal, sameTrace]
  exact ⟨rfl, callTrace_length _ _ _ _, result, kept⟩

end Discv5.Model.ByteEqual.ARM64
