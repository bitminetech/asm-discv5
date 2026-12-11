import Proofs.Discv5ShellReceiveARM64LinuxPublicMem

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline

set_option linter.unusedSimpArgs false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

@[simp] theorem override_readReg64 (s : State) (m : Memory) (r : Reg) :
    (s.setMem m).readReg64 r = s.readReg64 r := by cases r <;> rfl
@[simp] theorem override_readReg (s : State) (m : Memory) (w : Width) (r : Reg) :
    (s.setMem m).readReg w r = s.readReg w r := by cases w <;> simp [State.readReg, State.readReg32]
@[simp] theorem override_writeReg64 (s : State) (m : Memory) (r : Reg) (v : BitVec 64) :
    (s.setMem m).writeReg64 r v = (s.writeReg64 r v).setMem m := by cases r <;> rfl
@[simp] theorem override_writeReg (s : State) (m : Memory) (w : Width) (r : Reg) (v : BitVec 64) :
    (s.setMem m).writeReg w r v = (s.writeReg w r v).setMem m := by simp [State.writeReg]
@[simp] theorem override_mem (s : State) (m : Memory) : (s.setMem m).mem = m := rfl
@[simp] theorem override_pc (s : State) (m : Memory) : (s.setMem m).pc = s.pc := rfl
@[simp] theorem override_pstate (s : State) (m : Memory) : (s.setMem m).pstate = s.pstate := rfl
@[simp] theorem override_advance (s : State) (m : Memory) :
    (s.setMem m).advancePC = s.advancePC.setMem m := rfl
@[simp] theorem override_setPC (s : State) (m : Memory) (pc : Address) :
    (s.setMem m).setPC pc = (s.setPC pc).setMem m := rfl
@[simp] theorem override_setPState (s : State) (m : Memory) (p : PState) :
    (s.setMem m).setPState p = (s.setPState p).setMem m := rfl
@[simp] theorem override_status (s : State) (m : Memory) (status : ExecStatus) :
    (s.setMem m).setStatus status = (s.setStatus status).setMem m := rfl
@[simp] theorem override_addr (s : State) (m : Memory) (mode : AddrMode) :
    evalAddrMode (s.setMem m) mode = evalAddrMode s mode := by
  cases mode <;> simp [evalAddrMode]
@[simp] theorem override_alignment (s : State) (m : Memory) (mode : AddrMode) :
    checkAddrSPAligned (s.setMem m) mode = checkAddrSPAligned s mode := by
  unfold checkAddrSPAligned checkRegSPAligned
  cases mode.baseReg <;> rfl
@[simp] theorem override_if (p : Prop) [Decidable p] (s t : State) (m : Memory) :
    (if p then s else t).setMem m = if p then s.setMem m else t.setMem m := by
  split <;> rfl

private theorem pure_override (p : Program) (s : State) (m : Memory) (i : Instr)
    (pure : PureInstruction i) :
    p.evalInst i (s.setMem m) = (p.evalInst i s).setMem m := by
  cases i <;> simp only [PureInstruction] at pure <;> try contradiction
  all_goals simp only [Program.evalInst, execInstWithSvc]
  all_goals try simp only [execAddSubImm, execMoveWide, execBitfield, execLogicalShift,
    execAddSubShift, execCondSelect, execDataProc1, execDataProc2, execDataProc3, execLogicalImm,
    override_readReg, override_readReg64, override_pc, override_pstate, override_writeReg,
    override_writeReg64, override_advance, override_setPC, override_setPState, override_if]
  all_goals repeat' split <;> simp_all [State.setMem, State.readReg, State.readReg32,
    State.readReg64, State.writeReg, State.writeReg64, State.advancePC, State.setPC, State.setPState]
  all_goals repeat' split <;> simp_all

private theorem load_override (p : Program) (s : State) (m : Memory) {h}
    (w : RegWidth) (sz : MemWidth) (signed : Bool) (rt : Reg) (mode : AddrMode)
    (same : MemoryView h s.mem m) (visible : Visible h (evalAddrMode s mode).1 sz.bytes) :
    p.evalInst (.ldr w sz signed rt mode) (s.setMem m) = (p.evalInst (.ldr w sz signed rt mode) s).setMem m := by
  have data := same.readSized (evalAddrMode s mode).1 sz signed visible
  have readable := same.canRead (evalAddrMode s mode).1 sz.bytes visible
  simp only [Program.evalInst, execInstWithSvc, execLdr, override_alignment, override_addr, override_if,
    override_status, override_readReg, override_readReg64, override_writeReg, override_writeReg64,
    override_advance, override_setPC, override_setPState, override_mem]
  rw [← readable, ← data]
  cases wb : (evalAddrMode s mode).2 <;> try (rename_i pair; obtain ⟨r,v⟩ := pair; cases r)
  all_goals repeat' split <;> simp_all [State.setMem, State.writeReg, State.writeReg64, State.advancePC, State.setStatus]
  all_goals repeat' split <;> rfl

private theorem pair_load_override (p : Program) (s : State) (m : Memory) {h}
    (r1 r2 : Reg) (mode : AddrMode) (same : MemoryView h s.mem m)
    (visible : Visible h (evalAddrMode s mode).1 16) :
    p.evalInst (.ldp .W64 false r1 r2 mode) (s.setMem m) =
      (p.evalInst (.ldp .W64 false r1 r2 mode) s).setMem m := by
  let addr := (evalAddrMode s mode).1
  have low : Visible h addr 8 := visible.prefix (by decide)
  have hi : Visible h (addr + 8#64) 8 := visible.suffix (off := 8) (by decide)
  have data1 := same.read64 low
  have data2 := same.read64 hi
  have read1 := same.canRead addr 8 low
  have read2 := same.canRead (addr+8#64) 8 hi
  simp only [Program.evalInst, execInstWithSvc, execLdp, override_alignment, override_addr, override_if,
    override_status, override_readReg, override_readReg64, override_writeReg, override_writeReg64,
    override_advance, override_setPC, override_setPState, Bool.false_eq_true, ↓reduceIte,
    MemWidth.bytes, Memory.readSized, override_mem]
  dsimp only [addr] at data1 data2 read1 read2
  rw [← read1, ← read2, ← data1, ← data2]
  cases wb : (evalAddrMode s mode).2 <;> try (rename_i pair; obtain ⟨r,v⟩ := pair; cases r)
  all_goals repeat' split <;> simp_all [State.setMem, State.writeReg, State.writeReg64, State.advancePC, State.setStatus]
  all_goals repeat' split <;> rfl

private theorem store_public (p : Program) (s : State) (m : Memory) {h}
    (sz : MemWidth) (rt : Reg) (mode : AddrMode) (same : MemoryView h s.mem m) :
    PublicView h (p.evalInst (.str sz rt mode) s) (p.evalInst (.str sz rt mode) (s.setMem m)) := by
  have writable : s.mem.canWrite (evalAddrMode s mode).1 sz.bytes = m.canWrite (evalAddrMode s mode).1 sz.bytes :=
    same.allPerm _ _ _
  have memory := same.writeSized (evalAddrMode s mode).1 sz (s.readReg64 rt)
  simp only [Program.evalInst, execInstWithSvc, execStr, override_alignment, override_addr, override_if,
    override_status, override_readReg, override_readReg64, override_writeReg, override_writeReg64,
    override_advance, override_setPC, override_setPState, override_mem]
  rw [← writable]
  cases wb : (evalAddrMode s mode).2 <;> try (rename_i pair; obtain ⟨r,v⟩ := pair; cases r)
  all_goals repeat' split <;> simp_all [PublicView, State.setMem, State.writeReg, State.writeReg64, State.advancePC, State.setStatus]
  all_goals repeat' split <;> simp_all

private theorem pair_store_public (p : Program) (s : State) (m : Memory) {h}
    (r1 r2 : Reg) (mode : AddrMode) (same : MemoryView h s.mem m) :
    PublicView h (p.evalInst (.stp .W64 r1 r2 mode) s) (p.evalInst (.stp .W64 r1 r2 mode) (s.setMem m)) := by
  let addr := (evalAddrMode s mode).1
  have write1 : s.mem.canWrite addr 8 = m.canWrite addr 8 := same.allPerm _ _ _
  have write2 : s.mem.canWrite (addr+8#64) 8 = m.canWrite (addr+8#64) 8 := same.allPerm _ _ _
  have memory := (same.write64 addr (s.readReg64 r1)).write64 (addr+8#64) (s.readReg64 r2)
  simp only [Program.evalInst, execInstWithSvc, execStp, override_alignment, override_addr, override_if,
    override_status, override_readReg, override_readReg64, override_writeReg, override_writeReg64,
    override_advance, override_setPC, override_setPState, MemWidth.bytes, Memory.writeSized, override_mem]
  dsimp only [addr] at memory write1 write2
  rw [← write1, ← write2]
  cases wb : (evalAddrMode s mode).2 <;> try (rename_i pair; obtain ⟨r,v⟩ := pair; cases r)
  all_goals repeat' split <;> simp_all [PublicView, State.setMem, State.writeReg, State.writeReg64, State.advancePC, State.setStatus]
  all_goals repeat' split <;> simp_all

theorem supported_public (program : Program) (s t : State) (ins : Instr) {h}
    (same : PublicView h s t) (kind : supportedKind ins = true)
    (reads : ∀ a n, (Discv5.ShellSockaddr.ARM64.observe ins s).read = some (a,n) → Visible h a n) :
    PublicView h (program.evalInst ins s) (program.evalInst ins t) := by
  have override := same.replace
  have memory := same.2
  rw [override]
  cases ins <;> simp only [supportedKind] at kind <;> try contradiction
  all_goals try solve
    | rw [pure_override _ _ _ _ (by trivial)]
      refine ⟨rfl, ?_⟩
      rw [nonstore_memory _ _ _ (by trivial), override_mem]
      exact memory
  case ldr w sz signed rt mode =>
    rw [load_override _ _ _ _ _ _ _ _ memory (reads _ _ rfl)]
    refine ⟨rfl, ?_⟩
    rw [load_memory, override_mem]
    exact memory
  case str sz rt mode => exact store_public _ _ _ _ _ _ memory
  case ldp w signed r1 r2 mode =>
    cases w <;> cases signed <;> simp only [supportedKind] at kind <;> try contradiction
    rw [pair_load_override _ _ _ _ _ _ memory (reads _ _ rfl)]
    refine ⟨rfl, ?_⟩
    rw [pair_load_memory, override_mem]
    exact memory
  case stp w r1 r2 mode =>
    cases w <;> simp only [supportedKind] at kind <;> try contradiction
    exact pair_store_public _ _ _ _ _ _ memory

theorem public_observation {h s t} (same : PublicView h s t) (ins : Instr) :
    Discv5.ShellSockaddr.ARM64.observe ins s = Discv5.ShellSockaddr.ARM64.observe ins t := by
  rw [same.replace]
  cases ins <;> simp only [Discv5.ShellSockaddr.ARM64.observe, override_pc, override_addr]

end Discv5.ShellReceive.ARM64.Linux
