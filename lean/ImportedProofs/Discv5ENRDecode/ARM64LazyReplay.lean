import RlpProofs.ARM64.DecodeTraceAccess
import Proofs.ARM64.LinkedExecution

namespace Discv5.ENRDecode.ARM64

open Arm64
open Crypto.ARM64.Imported

set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

def eagerCell (cell : Option (Option Perm × BitVec 8)) : Option (Option Perm × BitVec 8) :=
  cell.map (fun (permission, byte) =>
    (permission.map (fun p => {p with lazyFree := false}), byte))

/-- Ghost memory used to instantiate a checked supplier proof. Physical
relaxation never changes the actual memory and requires a separate proof
that every observed read is already eager in the real execution. -/
def eagerOn (paint : BitVec 64 → Bool) (m : Memory) : Memory :=
  ⟨fun a => if paint a then eagerCell (m.cells a) else m.cells a⟩

theorem eagerOn_get (paint : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) :
    (eagerOn paint m).cells a = if paint a then eagerCell (m.cells a) else m.cells a := rfl

theorem eagerOn_cells {paint : BitVec 64 → Bool} {m : Memory} {a : BitVec 64}
    (stable : paint a = false ∨ m.isLazyFree a = false) :
    (eagerOn paint m).cells a = m.cells a := by
  rcases stable with notMarked | eager
  · simp only [eagerOn, notMarked, Bool.false_eq_true, if_false]
  · change (if paint a then _ else _) = _
    split
    · cases raw : m.cells a with
      | none => rfl
      | some cell =>
        obtain ⟨permission, byte⟩ := cell
        cases permission with
        | none => rfl
        | some permission =>
          have already : permission.lazyFree = false := by simpa only [Memory.isLazyFree, raw] using eager
          cases permission
          subst_vars
          rfl
    · rfl

@[simp] theorem eagerOn_read8 (paint : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) :
    (eagerOn paint m).read8 a = m.read8 a := by
  unfold Memory.read8
  rw [eagerOn_get]
  by_cases marked : paint a = true
  · rw [if_pos marked]
    cases m.cells a with
    | none => rfl
    | some cell => cases cell; rfl
  · rw [if_neg marked]

@[simp] theorem eagerOn_perm (paint : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) :
    (eagerOn paint m).perm a = m.perm a := by
  unfold Memory.perm
  rw [eagerOn_get]
  by_cases marked : paint a = true
  · rw [if_pos marked]
    cases m.cells a with
    | none => rfl
    | some cell =>
      obtain ⟨permission, byte⟩ := cell
      cases permission <;> rfl
  · rw [if_neg marked]

theorem eagerOn_marked (paint : BitVec 64 → Bool) (m : Memory) {a : BitVec 64} (marked : paint a = true) :
    (eagerOn paint m).isLazyFree a = false := by
  unfold Memory.isLazyFree eagerOn
  simp only [marked, if_true]
  cases raw : m.cells a with
  | none => rfl
  | some cell =>
    obtain ⟨permission, byte⟩ := cell
    cases permission <;> rfl

theorem eagerOn_allPerm (paint : BitVec 64 → Bool) (m : Memory) (pred : Option Perm → Bool)
    (address : BitVec 64) (n : Nat) :
    (eagerOn paint m).allPerm pred address n = m.allPerm pred address n := by
  induction n generalizing address with
  | zero => rfl
  | succ n ih => simp only [Memory.allPerm, eagerOn_perm, ih]

@[simp] theorem eagerOn_canWrite (paint : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) (n : Nat) :
    (eagerOn paint m).canWrite a n = m.canWrite a n := eagerOn_allPerm _ _ _ _ _

theorem eagerOn_write8 (paint : BitVec 64 → Bool) (m : Memory) (a : BitVec 64) (byte : BitVec 8) :
    eagerOn paint (m.write8 a byte) = (eagerOn paint m).write8 a byte := by
  suffices same : (eagerOn paint (m.write8 a byte)).cells = ((eagerOn paint m).write8 a byte).cells by
    generalize eagerOn paint (m.write8 a byte) = x at same ⊢
    generalize (eagerOn paint m).write8 a byte = y at same ⊢
    cases x
    cases y
    exact congrArg Memory.mk same
  funext p
  by_cases atStore : p = a
  · subst p
    unfold eagerOn Memory.write8 Memory.rawPerm
    cases painted : paint a <;> simp only [painted, Bool.false_eq_true, if_false, if_true]
    all_goals
    · cases raw : m.cells a with
      | none => rfl
      | some cell =>
        obtain ⟨permission, _⟩ := cell
        cases permission <;> rfl
  · unfold eagerOn Memory.write8
    simp only [if_neg atStore]

theorem eagerOn_writeSized (paint : BitVec 64 → Bool) (m : Memory)
    (size : MemWidth) (a : BitVec 64) (value : BitVec 64) :
    eagerOn paint (m.writeSized size a value) = (eagerOn paint m).writeSized size a value := by
  cases size <;> simp only [Memory.writeSized, Memory.write16, Memory.write32, Memory.write64, eagerOn_write8]

def ReadBeforeStep (m : Memory) (paint : BitVec 64 → Bool) (instruction : Instr) (s : State) : Prop :=
  ∀ access ∈ dataAccesses instruction s, access.write = false →
    ∀ i < access.bytes, paint (access.address + BitVec.ofNat 64 i) = true →
      m.isLazyFree (access.address + BitVec.ofNat 64 i) = false

theorem eagerOn_readCells {m : Memory} {paint : BitVec 64 → Bool} {instruction : Instr} {s : State}
    (ready : ReadBeforeStep m paint instruction s) {access : DataAccess}
    (member : access ∈ dataAccesses instruction s) (read : access.write = false) :
    CellsOnRange (eagerOn paint m) m access.address access.bytes := by
  intro i hi
  cases marked : paint (access.address + BitVec.ofNat 64 i)
  · exact eagerOn_cells (.inl marked)
  · exact eagerOn_cells (.inr (ready access member read i hi marked))

theorem eagerOn_execLdr (paint : BitVec 64 → Bool) (s : State) (width : Width)
    (size : MemWidth) (signed : Bool) (rt : Reg) (addr : AddrMode)
    (ready : ReadBeforeStep s.mem paint (.ldr width size signed rt addr) s) :
    execLdr width size signed rt addr (s.setMem (eagerOn paint s.mem)) =
      let t := execLdr width size signed rt addr s
      t.setMem (eagerOn paint t.mem) := by
  let a : DataAccess := ⟨false, (evalAddrMode s addr).1, size.bytes⟩
  have cells := eagerOn_readCells ready (access := a) (by simp [a, dataAccesses]) rfl
  have same := locality_ldr_setMem width size signed rt addr (s.setMem (eagerOn paint s.mem)) s.mem cells
  rw [locality_setMem_twice, locality_setMem_self] at same
  have memory := locality_ldr_mem width size signed rt addr s
  have ghostMem : (execLdr width size signed rt addr (s.setMem (eagerOn paint s.mem))).mem =
      eagerOn paint s.mem := locality_ldr_mem width size signed rt addr _
  have transport := congrArg (fun t : State => t.setMem (eagerOn paint s.mem)) same
  change execLdr width size signed rt addr (s.setMem (eagerOn paint s.mem)) =
    (execLdr width size signed rt addr s).setMem (eagerOn paint (execLdr width size signed rt addr s).mem)
  rw [memory]
  dsimp only at transport
  rw [locality_setMem_twice] at transport
  exact (locality_setMem_self _).symm.trans
    ((congrArg _ ghostMem).trans transport.symm)

theorem eagerOn_execLdp (paint : BitVec 64 → Bool) (s : State) (width : Width)
    (signed : Bool) (rt1 rt2 : Reg) (addr : AddrMode)
    (ready : ReadBeforeStep s.mem paint (.ldp width signed rt1 rt2 addr) s) :
    execLdp width signed rt1 rt2 addr (s.setMem (eagerOn paint s.mem)) =
      let t := execLdp width signed rt1 rt2 addr s
      t.setMem (eagerOn paint t.mem) := by
  have first := eagerOn_readCells ready (locality_ldp_first_member width signed rt1 rt2 addr s) rfl
  have second := eagerOn_readCells ready (locality_ldp_second_member width signed rt1 rt2 addr s) rfl
  have same := locality_ldp_setMem width signed rt1 rt2 addr (s.setMem (eagerOn paint s.mem)) s.mem first second
  rw [locality_setMem_twice, locality_setMem_self] at same
  have memory := locality_ldp_mem width signed rt1 rt2 addr s
  have ghostMem : (execLdp width signed rt1 rt2 addr (s.setMem (eagerOn paint s.mem))).mem =
      eagerOn paint s.mem := locality_ldp_mem width signed rt1 rt2 addr _
  have transport := congrArg (fun t : State => t.setMem (eagerOn paint s.mem)) same
  change execLdp width signed rt1 rt2 addr (s.setMem (eagerOn paint s.mem)) =
    (execLdp width signed rt1 rt2 addr s).setMem (eagerOn paint (execLdp width signed rt1 rt2 addr s).mem)
  rw [memory]
  dsimp only at transport
  rw [locality_setMem_twice] at transport
  exact (locality_setMem_self _).symm.trans
    ((congrArg _ ghostMem).trans transport.symm)

theorem eagerOn_execStr (paint : BitVec 64 → Bool) (s : State)
    (size : MemWidth) (rt : Reg) (addr : AddrMode) :
    execStr size rt addr (s.setMem (eagerOn paint s.mem)) =
      let t := execStr size rt addr s
      t.setMem (eagerOn paint t.mem) := by
  unfold execStr
  simp only [locality_alignment_setMem, locality_address_setMem, locality_mem_setMem,
    eagerOn_canWrite, locality_read_setMem]
  split
  · rw [locality_status_setMem, locality_mem_status]
  · split
    · rw [locality_status_setMem, locality_mem_status]
    · cases (evalAddrMode s addr).2 <;> simp [← eagerOn_writeSized]

theorem eagerOn_execStp (paint : BitVec 64 → Bool) (s : State) (width : Width)
    (rt1 rt2 : Reg) (addr : AddrMode) :
    execStp width rt1 rt2 addr (s.setMem (eagerOn paint s.mem)) =
      let t := execStp width rt1 rt2 addr s
      t.setMem (eagerOn paint t.mem) := by
  cases width <;> unfold execStp <;>
    simp only [locality_alignment_setMem, locality_address_setMem, locality_mem_setMem,
    eagerOn_canWrite, locality_read_setMem]
  all_goals split
  all_goals first | rw [locality_status_setMem, locality_mem_status] | split
  all_goals first | rw [locality_status_setMem, locality_mem_status] |
    (cases (evalAddrMode s addr).2 <;> simp [← eagerOn_writeSized])

private theorem readonlyReplay (paint : BitVec 64 → Bool) (s : State) (step : State → State)
    (locality : ∀ m, step (s.setMem m) = (step s).setMem m) :
    step (s.setMem (eagerOn paint s.mem)) =
      (step s).setMem (eagerOn paint (step s).mem) := by
  have mem : (step s).mem = s.mem := by
    simpa using congrArg State.mem (locality s.mem)
  rw [mem, locality]

def replayExec (inst : Instr) (s : State) : State := execInstWithSvc noSyscalls inst s

inductive ReplayClass : Instr → Prop where
  | load : ReplayClass (.ldr w z signed rt addr)
  | loadPair : ReplayClass (.ldp w signed rt1 rt2 addr)
  | store : ReplayClass (.str z rt addr)
  | storePair : ReplayClass (.stp w rt1 rt2 addr)
  | free : memoryFreeInstruction inst = true → ReplayClass inst
  | select : ReplayClass (.condSelect w op rd rn rm condition)
  | data2 : ReplayClass (.dataProc2 w op rd rn rm)
  | carry : ReplayClass (.addSubCarry w op rd rn rm)
  | data3 : ReplayClass (.dataProc3 w op rd rn rm ra)
  | call : ReplayClass (.bl off)
  | nop : ReplayClass .nop

private theorem replayClass (inst : Instr) (allowed : Rlp.ARM64.instructionClass inst = true) :
    ReplayClass inst := by
  cases inst <;> first
    | exact .load
    | exact .loadPair
    | exact .store
    | exact .storePair
    | exact .free rfl
    | exact .select
    | exact .data2
    | exact .call
    | exact .nop
    | exact Bool.noConfusion allowed

private inductive ReplayExtra : Instr → Prop where
  | select : ReplayExtra (.condSelect w op rd rn rm condition)
  | data2 : ReplayExtra (.dataProc2 w op rd rn rm)
  | carry : ReplayExtra (.addSubCarry w op rd rn rm)
  | data3 : ReplayExtra (.dataProc3 w op rd rn rm ra)
  | call : ReplayExtra (.bl off)
  | nop : ReplayExtra .nop

private theorem replayExtra_setMem {inst : Instr} (instruction : ReplayExtra inst)
    (s : State) (m : Memory) :
    replayExec inst (s.setMem m) = (replayExec inst s).setMem m := by
  have read (w : Width) (r : Reg) : (s.setMem m).readReg w r = s.readReg w r := by
    cases w <;> cases r <;> rfl
  have read32 (r : Reg) : (s.setMem m).readReg32 r = s.readReg32 r := by
    cases r <;> rfl
  have flags : (s.setMem m).pstate = s.pstate := rfl
  have pc : (s.setMem m).pc = s.pc := rfl
  have setFlags (q : State) (f : PState) : (q.setMem m).setPState f = (q.setPState f).setMem m := rfl
  cases instruction
  case carry w op rd rn rm =>
    cases w <;> cases op <;>
      simp only [replayExec, execInstWithSvc, execAddSubCarry, evalAddSub, read, flags, setFlags,
        locality_writeReg_setMem] <;> rfl
  all_goals
    simp only [replayExec, execInstWithSvc, execCondSelect, execDataProc2, execDataProc3,
      read, read32, locality_read_setMem, flags, pc, locality_writeReg_setMem,
      locality_writeReg64_setMem, locality_advance_setMem] <;> rfl

theorem eagerOn_exec (paint : BitVec 64 → Bool) (s : State) (inst : Instr)
    (supported : ReplayClass inst)
    (ready : ReadBeforeStep s.mem paint inst s) :
    let t := replayExec inst s
    replayExec inst (s.setMem (eagerOn paint s.mem)) =
      t.setMem (eagerOn paint t.mem) := by
  cases supported
  case load => exact eagerOn_execLdr _ _ _ _ _ _ _ ready
  case loadPair => exact eagerOn_execLdp _ _ _ _ _ _ _ ready
  case store => exact eagerOn_execStr _ _ _ _ _
  case storePair => exact eagerOn_execStp _ _ _ _ _ _
  case free proof =>
    apply readonlyReplay
    exact memory_free_setMem _ proof s
  case select =>
    apply readonlyReplay
    exact replayExtra_setMem .select s
  case data2 =>
    apply readonlyReplay
    exact replayExtra_setMem .data2 s
  case carry =>
    apply readonlyReplay
    exact replayExtra_setMem .carry s
  case data3 =>
    apply readonlyReplay
    exact replayExtra_setMem .data3 s
  case call =>
    apply readonlyReplay
    exact replayExtra_setMem .call s
  case nop =>
    apply readonlyReplay
    exact replayExtra_setMem .nop s

theorem observation_setMem (inst : Instr) (s : State) (m : Memory) :
    Rlp.ARM64.observation inst (s.setMem m) = Rlp.ARM64.observation inst s := by
  unfold Rlp.ARM64.observation
  have access : dataAccesses inst (s.setMem m) = dataAccesses inst s := by
    cases inst <;> simp [dataAccesses]
  rw [access]
  have timing : Rlp.ARM64.timingInputs inst (s.setMem m) = Rlp.ARM64.timingInputs inst s := by
    unfold Rlp.ARM64.timingInputs
    split <;> rfl
  rw [timing]
  rfl

theorem eagerOn_fetchMem (prog : Program) (paint : BitVec 64 → Bool)
    (m : Memory) (pc : BitVec 64) :
    prog.fetchMem (eagerOn paint m) pc = prog.fetchMem m pc := by
  unfold Program.fetchMem
  have executable : (eagerOn paint m).canExec pc 4 = m.canExec pc 4 := eagerOn_allPerm _ _ _ _ _
  rw [executable]
  simp only [Memory.read32, eagerOn_read8]

private theorem replayEval (base : BitVec 64) (inst : Instr) (s : State)
    (allowed : Rlp.ARM64.instructionClass inst = true) :
    (Rlp.ARM64.program base).evalInst inst s = replayExec inst s := by
  have supported := replayClass inst allowed
  clear allowed
  cases supported
  case free h =>
    have permitted : permittedInstruction inst = true := by
      cases inst <;> simp_all [memoryFreeInstruction, permittedInstruction]
    exact evalInst_permitted base inst permitted s
  all_goals rfl

theorem replayRetirement {P : BitVec 64 → Prop} {base : BitVec 64} {s ghost : State}
    {inst : Instr} (paint : BitVec 64 → Bool)
    (one : Rlp.ARM64.ProtectedRetirement P base (s.setMem (eagerOn paint s.mem)) inst ghost)
    (ready : ReadBeforeStep s.mem paint inst s) :
    Rlp.ARM64.ProtectedRetirement P base s inst (replayExec inst s) ∧
      ghost = (replayExec inst s).setMem (eagerOn paint (replayExec inst s).mem) := by
  obtain ⟨decoded, step, live⟩ := Rlp.ARM64.retire_sound one.retired
  have running : s.status = .Running := by cases step <;> assumption
  have actual : (Rlp.ARM64.program base).fetchMem s.mem s.pc = some inst := by
    change (Rlp.ARM64.program base).fetchMem (eagerOn paint s.mem) s.pc = some inst at decoded
    rwa [eagerOn_fetchMem] at decoded
  have eqGhost : (Rlp.ARM64.program base).evalInst inst (s.setMem (eagerOn paint s.mem)) = ghost := by
    cases step with
    | exec _ other => rw [Option.some.inj (decoded.symm.trans other)]
    | halt_unmapped _ _ _ => exact ExecStatus.noConfusion live
    | extern _ hooked _ _ => simp [Rlp.ARM64.program_no_hooks] at hooked
    | extern_fault _ hooked _ => simp [Rlp.ARM64.program_no_hooks] at hooked
  rw [replayEval _ _ _ one.classOK] at eqGhost
  have same := eqGhost.symm.trans (eagerOn_exec paint s inst (replayClass inst one.classOK) ready)
  have alive : (replayExec inst s).status = .Running := (congrArg State.status same).symm.trans live
  refine ⟨⟨?_, one.classOK, one.fetch, ?_, one.origin⟩, same⟩
  · have ev := replayEval base inst s one.classOK
    simp [Rlp.ARM64.retire, running, actual, ev, alive]
  · have access : dataAccesses inst (s.setMem (eagerOn paint s.mem)) = dataAccesses inst s := by
      cases inst <;> simp [dataAccesses]
    have footprint := one.data
    unfold ProtectedAccesses at footprint ⊢
    rwa [access] at footprint

theorem write8_lazy (m : Memory) (base a : BitVec 64) (value : BitVec 8) :
    (m.write8 base value).isLazyFree a = if a = base then false else m.isLazyFree a := by
  by_cases atStore : a = base
  · subst a
    simp only [Memory.isLazyFree, Memory.write8, if_true]
    cases m.rawPerm base <;> rfl
  · simp [Memory.isLazyFree, Memory.write8, atStore]

theorem writeSized_eagerPreserved (m : Memory) (z : MemWidth) (base a : BitVec 64)
    (value : BitVec 64) (eager : m.isLazyFree a = false) :
    (m.writeSized z base value).isLazyFree a = false := by
  cases z <;> simp [Memory.writeSized, Memory.write16, Memory.write32, Memory.write64, eager]

theorem writeSized_eagerWritten (m : Memory) (z : MemWidth) (base : BitVec 64)
    (value : BitVec 64) (i : Nat) (inside : i < z.bytes) :
    (m.writeSized z base value).isLazyFree (base + BitVec.ofNat 64 i) = false := by
  cases z <;> simp only [MemWidth.bytes] at inside
  all_goals
    interval_cases i <;>
      simp [Memory.writeSized, Memory.write16, Memory.write32, Memory.write64]

theorem readBefore_of_observation {paint : BitVec 64 → Bool} {s : State} {inst : Instr}
    (reads : ∀ a ∈ (Rlp.ARM64.observation inst s).reads, paint a = true → s.mem.isLazyFree a = false) :
    ReadBeforeStep s.mem paint inst s := by
  intro access member read i inside marked
  apply reads _ _ marked
  apply List.mem_flatMap.mpr
  refine ⟨access, List.mem_filter.mpr ⟨member, by simp [read]⟩, ?_⟩
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr inside, rfl⟩

private theorem writtenAccess_of_observation {s : State} {inst : Instr} {a : BitVec 64}
    (taken : a ∈ (Rlp.ARM64.observation inst s).writes) :
    ∃ access ∈ dataAccesses inst s, access.write = true ∧
      ∃ i < access.bytes, a = access.address + BitVec.ofNat 64 i := by
  obtain ⟨access, available, listed⟩ := List.mem_flatMap.mp taken
  obtain ⟨member, write⟩ := List.mem_filter.mp available
  change a ∈ (List.range access.bytes).map (fun i => access.address + BitVec.ofNat 64 i) at listed
  obtain ⟨i, inside, addr⟩ := List.mem_map.mp listed
  exact ⟨access, member, write, i, List.mem_range.mp inside, addr.symm⟩

private theorem execStr_memory (s : State) (z : MemWidth) (rt : Reg) (addr : AddrMode)
    (live : (execStr z rt addr s).status = .Running) :
    (execStr z rt addr s).mem = s.mem.writeSized z (evalAddrMode s addr).1 (s.readReg64 rt) := by
  unfold execStr at live ⊢
  generalize evalAddrMode s addr = e at live ⊢
  obtain ⟨ea, wb⟩ := e
  dsimp only at live ⊢
  split at live
  · exact ExecStatus.noConfusion live
  next aligned =>
    rw [if_neg aligned]
    split at live
    · exact ExecStatus.noConfusion live
    next allowed =>
      rw [if_neg allowed]
      cases wb <;> simp

private theorem execStp_memory (s : State) (w : Width) (rt1 rt2 : Reg) (addr : AddrMode)
    (live : (execStp w rt1 rt2 addr s).status = .Running) :
    let size := pairSize w false
    let step := pairStep w false
    let base := (evalAddrMode s addr).1
    (execStp w rt1 rt2 addr s).mem =
      (s.mem.writeSized size base (s.readReg64 rt1)).writeSized size (base + step) (s.readReg64 rt2) := by
  cases w <;> unfold execStp at live ⊢
  all_goals
    generalize evalAddrMode s addr = e at live ⊢
    obtain ⟨ea, wb⟩ := e
    dsimp only at live ⊢
    split at live
    · exact ExecStatus.noConfusion live
    next aligned =>
      rw [if_neg aligned]
      split at live
      · exact ExecStatus.noConfusion live
      next allowed =>
        rw [if_neg allowed]
        cases wb <;> simp [pairSize, pairStep]

private theorem storedPermission (m : Memory) (p a : BitVec 64) (b : BitVec 8) :
    (m.write8 p b).perm a = m.perm a := by
  by_cases eq : a = p
  · subst a
    simp only [Memory.perm, Memory.write8, Memory.rawPerm]
    cases m.cells p with
    | none => rfl
    | some cell =>
      obtain ⟨permission, byte⟩ := cell
      cases permission <;> rfl
  · simp [Memory.perm, Memory.rawPerm, Memory.write8, eq]

private theorem sizedPermission (m : Memory) (z : MemWidth) (p a v : BitVec 64) :
    (m.writeSized z p v).perm a = m.perm a := by
  cases z <;> simp only [Memory.writeSized, Memory.write16, Memory.write32, Memory.write64, storedPermission]

/-- A successful replay can initialize a lazy byte but cannot change its access rights. -/
theorem replayExec_perm (s : State) (inst : Instr) (a : BitVec 64)
    (supported : ReplayClass inst) (live : (replayExec inst s).status = .Running) :
    (replayExec inst s).mem.perm a = s.mem.perm a := by
  have pure {op : Instr} (locality : ∀ m, replayExec op (s.setMem m) = (replayExec op s).setMem m) :
      (replayExec op s).mem.perm a = s.mem.perm a := by
    have same : (replayExec op s).mem = s.mem := by
      simpa using congrArg State.mem (locality s.mem)
    rw [same]
  cases supported
  case store z rt addr =>
    change (execStr z rt addr s).mem.perm a = _
    rw [execStr_memory _ _ _ _ live, sizedPermission]
  case storePair w r t addr =>
    change (execStp w r t addr s).mem.perm a = _
    rw [execStp_memory _ _ _ _ _ live, sizedPermission, sizedPermission]
  case load w z signed rt addr =>
    change (execLdr w z signed rt addr s).mem.perm a = _
    rw [locality_ldr_mem]
  case loadPair w signed rt1 rt2 addr =>
    change (execLdp w signed rt1 rt2 addr s).mem.perm a = _
    rw [locality_ldp_mem]
  case free h => exact pure (memory_free_setMem _ h s)
  case select => exact pure (replayExtra_setMem .select s)
  case data2 => exact pure (replayExtra_setMem .data2 s)
  case carry => exact pure (replayExtra_setMem .carry s)
  case data3 => exact pure (replayExtra_setMem .data3 s)
  case call => exact pure (replayExtra_setMem .call s)
  case nop => exact pure (replayExtra_setMem .nop s)

theorem decodeRetirement_perm {P : BitVec 64 → Prop} {base : BitVec 64} {s t : State}
    {inst : Instr} (one : Rlp.ARM64.ProtectedRetirement P base s inst t) (a : BitVec 64) :
    t.mem.perm a = s.mem.perm a := by
  obtain ⟨decoded, step, live⟩ := Rlp.ARM64.retire_sound one.retired
  have next : (Rlp.ARM64.program base).evalInst inst s = t := by
    cases step with
    | exec _ other => rw [Option.some.inj (decoded.symm.trans other)]
    | halt_unmapped _ _ _ => exact ExecStatus.noConfusion live
    | extern _ hooked _ _ => simp [Rlp.ARM64.program_no_hooks] at hooked
    | extern_fault _ hooked _ => simp [Rlp.ARM64.program_no_hooks] at hooked
  rw [replayEval _ _ _ one.classOK] at next
  subst t
  exact replayExec_perm s inst a (replayClass inst one.classOK) live

theorem decodePath_perm {P : BitVec 64 → Prop} {base ret : BitVec 64} {s t : State}
    {events : List Rlp.Baseline.Event} (path : Rlp.ARM64.ProtectedPath P base ret s events t)
    (a : BitVec 64) : t.mem.perm a = s.mem.perm a := by
  induction path with
  | finish one _ => exact decodeRetirement_perm one a
  | more one _ _ ih => exact ih.trans (decodeRetirement_perm one a)

private theorem execStr_eager (s : State) (z : MemWidth) (rt : Reg) (addr : AddrMode) (a : BitVec 64)
    (live : (execStr z rt addr s).status = .Running)
    (ready : s.mem.isLazyFree a = false ∨ a ∈ (Rlp.ARM64.observation (.str z rt addr) s).writes) :
    (execStr z rt addr s).mem.isLazyFree a = false := by
  rw [execStr_memory s z rt addr live]
  rcases ready with prior | written
  · exact writeSized_eagerPreserved _ _ _ _ _ prior
  · obtain ⟨access, member, _, i, inside, field⟩ := writtenAccess_of_observation written
    simp [dataAccesses] at member
    subst access
    exact field ▸ writeSized_eagerWritten _ _ _ _ _ inside

private theorem execStp_eager (s : State) (w : Width) (rt1 rt2 : Reg) (addr : AddrMode) (a : BitVec 64)
    (live : (execStp w rt1 rt2 addr s).status = .Running)
    (ready : s.mem.isLazyFree a = false ∨ a ∈ (Rlp.ARM64.observation (.stp w rt1 rt2 addr) s).writes) :
    (execStp w rt1 rt2 addr s).mem.isLazyFree a = false := by
  rw [execStp_memory s w rt1 rt2 addr live]
  rcases ready with prior | written
  · exact writeSized_eagerPreserved _ _ _ _ _ (writeSized_eagerPreserved _ _ _ _ _ prior)
  · obtain ⟨access, member, _, i, inside, field⟩ := writtenAccess_of_observation written
    simp [dataAccesses] at member
    rcases member with first | second
    · subst access
      exact writeSized_eagerPreserved _ _ _ _ _ (field ▸ writeSized_eagerWritten _ _ _ _ _ inside)
    · subst access
      exact field ▸ writeSized_eagerWritten _ _ _ _ _ inside

private theorem readonly_eager {s : State} {inst : Instr} {a : BitVec 64}
    (locality : ∀ m, replayExec inst (s.setMem m) = (replayExec inst s).setMem m)
    (noWrites : (Rlp.ARM64.observation inst s).writes = [])
    (ready : s.mem.isLazyFree a = false ∨ a ∈ (Rlp.ARM64.observation inst s).writes) :
    (replayExec inst s).mem.isLazyFree a = false := by
  have mem : (replayExec inst s).mem = s.mem := by
    simpa using congrArg State.mem (locality s.mem)
  rw [mem]
  simpa [noWrites] using ready

theorem replayExec_eager_of_class (s : State) (inst : Instr) (a : BitVec 64)
    (supported : ReplayClass inst)
    (live : (replayExec inst s).status = .Running)
    (ready : s.mem.isLazyFree a = false ∨ a ∈ (Rlp.ARM64.observation inst s).writes) :
    (replayExec inst s).mem.isLazyFree a = false := by
  cases supported
  case store => exact execStr_eager _ _ _ _ _ live ready
  case storePair => exact execStp_eager _ _ _ _ _ _ live ready
  case load w z signed rt addr =>
    change (execLdr w z signed rt addr s).mem.isLazyFree a = false
    rw [locality_ldr_mem]
    simpa [Rlp.ARM64.observation, dataAccesses] using ready
  case loadPair w signed rt1 rt2 addr =>
    change (execLdp w signed rt1 rt2 addr s).mem.isLazyFree a = false
    rw [locality_ldp_mem]
    simpa [Rlp.ARM64.observation, dataAccesses] using ready
  case free h =>
    apply readonly_eager (memory_free_setMem _ h s) _ ready
    cases inst <;> simp_all [memoryFreeInstruction, Rlp.ARM64.observation, dataAccesses]
  case select =>
    exact readonly_eager (replayExtra_setMem .select s) rfl ready
  case data2 =>
    exact readonly_eager (replayExtra_setMem .data2 s) rfl ready
  case carry =>
    exact readonly_eager (replayExtra_setMem .carry s) rfl ready
  case data3 =>
    exact readonly_eager (replayExtra_setMem .data3 s) rfl ready
  case call =>
    exact readonly_eager (replayExtra_setMem .call s) rfl ready
  case nop =>
    exact readonly_eager (replayExtra_setMem .nop s) rfl ready

theorem replayExec_eager (s : State) (inst : Instr) (a : BitVec 64)
    (allowed : Rlp.ARM64.instructionClass inst = true)
    (live : (replayExec inst s).status = .Running)
    (ready : s.mem.isLazyFree a = false ∨ a ∈ (Rlp.ARM64.observation inst s).writes) :
    (replayExec inst s).mem.isLazyFree a = false :=
  replayExec_eager_of_class s inst a (replayClass inst allowed) live ready

private theorem writeSized_cellsOutside (m : Memory) (z : MemWidth) (base a : BitVec 64) (value : BitVec 64)
    (outside : ∀ i < z.bytes, a ≠ base + BitVec.ofNat 64 i) :
    (m.writeSized z base value).cells a = m.cells a := by
  have n0 : a ≠ base := by simpa using outside 0 (by cases z <;> decide)
  cases z <;> simp only [MemWidth.bytes] at outside
  all_goals
    simp [Memory.writeSized, Memory.write64, Memory.write32, Memory.write16, Memory.write8,
      n0, outside]

private theorem readonly_cells {inst : Instr} (s : State) (a : BitVec 64)
    (locality : replayExec inst (s.setMem s.mem) = (replayExec inst s).setMem s.mem) :
    (replayExec inst s).mem.cells a = s.mem.cells a := by
  simpa using congrArg (fun t : State => t.mem.cells a) locality

theorem replayExec_cellsOutside (s : State) (inst : Instr) (a : BitVec 64)
    (supported : ReplayClass inst) (live : (replayExec inst s).status = .Running)
    (outside : a ∉ (Rlp.ARM64.observation inst s).writes) :
    (replayExec inst s).mem.cells a = s.mem.cells a := by
  cases supported
  case store z rt addr =>
    change (execStr z rt addr s).mem.cells a = _
    rw [execStr_memory s z rt addr live]
    apply writeSized_cellsOutside
    intro i fits hit
    apply outside
    simp only [Rlp.ARM64.observation, dataAccesses, List.filter_cons, List.filter_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, ite_true]
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr fits, hit.symm⟩
  case storePair w rt1 rt2 addr =>
    change (execStp w rt1 rt2 addr s).mem.cells a = _
    rw [execStp_memory s w rt1 rt2 addr live]
    have notPair : ∀ (access : DataAccess), access ∈ dataAccesses (.stp w rt1 rt2 addr) s →
        ∀ i < access.bytes, a ≠ access.address + BitVec.ofNat 64 i := by
      intro access member i fits hit
      apply outside
      apply List.mem_flatMap.mpr
      have writable : access.write = true := by simp [dataAccesses] at member; rcases member with rfl | rfl <;> rfl
      exact ⟨access, List.mem_filter.mpr ⟨member, writable⟩, List.mem_map.mpr ⟨i, List.mem_range.mpr fits, hit.symm⟩⟩
    rw [writeSized_cellsOutside, writeSized_cellsOutside]
    · exact notPair ⟨true, (evalAddrMode s addr).1, (pairSize w false).bytes⟩ (by cases w <;> simp [dataAccesses, pairSize])
    · exact notPair ⟨true, (evalAddrMode s addr).1 + pairStep w false, (pairSize w false).bytes⟩ (by cases w <;> simp [dataAccesses, pairSize, pairStep])
  case load => exact congrArg (·.cells a) (locality_ldr_mem ..)
  case loadPair => exact congrArg (·.cells a) (locality_ldp_mem ..)
  case free h =>
    have eq := congrArg (fun t : State => t.mem.cells a) (memory_free_setMem _ h s s.mem)
    simpa using eq
  case select =>
    exact readonly_cells s a (replayExtra_setMem .select s s.mem)
  case data2 =>
    exact readonly_cells s a (replayExtra_setMem .data2 s s.mem)
  case carry =>
    exact readonly_cells s a (replayExtra_setMem .carry s s.mem)
  case data3 =>
    exact readonly_cells s a (replayExtra_setMem .data3 s s.mem)
  case call => rfl
  case nop => rfl

theorem cryptoReplayClass (inst : Instr) (allowed : Crypto.Poly1305.ARM64.localInstruction inst = true) :
    ReplayClass inst := by
  obtain h | h := Crypto.Poly1305.ARM64.local_cases allowed
  · cases inst <;> first
      | exact .load
      | exact .loadPair
      | exact .store
      | exact .storePair
      | exact .free rfl
      | exact Bool.noConfusion h
  · cases inst <;> first
      | exact .carry
      | exact .data3
      | exact .select
      | exact Bool.noConfusion h

end Discv5.ENRDecode.ARM64
