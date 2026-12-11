import Proofs.Discv5ShellReceiveARM64LinuxEndpointCall

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def supportedKind : Instr → Bool
  | .nop | .logicalShift .. | .addSubImm .. | .addSubShift .. | .moveWide .. |
    .dataProc3 .. | .dataProc1 .. | .logicalImm .. | .tbz .. | .bCond .. | .b .. | .bl .. | .adr .. | .cbz .. |
    .condSelect .. | .bitfield .. | .dataProc2 .. | .ret .. => true
  | .ldr _ .B8 _ _ _ | .ldr _ .H16 _ _ _ | .ldr _ .W32 _ _ _ | .ldr _ .X64 _ _ _ => true
  | .str .B8 _ _ | .str .W32 _ _ | .str .X64 _ _ => true
  | .ldp .W64 false _ _ _ | .stp .W64 _ _ _ => true
  | _ => false

def registerSafe (r : BitVec 5) : Instr → Bool
  | .logicalShift _ _ rd .. | .addSubImm _ _ rd .. | .addSubShift _ _ rd .. |
    .moveWide _ _ rd .. | .dataProc3 _ _ rd .. | .dataProc1 _ _ rd .. |
    .logicalImm _ _ rd .. | .condSelect _ _ rd .. | .bitfield _ _ rd .. |
    .dataProc2 _ _ rd .. | .adr _ rd .. => decide (rd ≠ .gpr r)
  | .ldr _ _ _ rt mode => decide (rt ≠ .gpr r) && decide (mode.baseReg ≠ .gpr r)
  | .str _ _ mode => decide (mode.baseReg ≠ .gpr r)
  | .ldp _ _ rt rt2 mode => decide (rt ≠ .gpr r) && decide (rt2 ≠ .gpr r) && decide (mode.baseReg ≠ .gpr r)
  | .stp _ _ _ mode => decide (mode.baseReg ≠ .gpr r)
  | _ => true

def ambient (s : State) : State :=
  {s with pc := 0, sp := 0, regs := RegFile.empty, mem := Memory.empty, pstate := PState.zero, status := .Running}

@[simp] theorem ambient_setPC (s : State) (pc : Address) : ambient (s.setPC pc) = ambient s := rfl
@[simp] theorem ambient_advance (s : State) : ambient s.advancePC = ambient s := rfl
@[simp] theorem ambient_pstate (s : State) (p : PState) : ambient (s.setPState p) = ambient s := rfl
@[simp] theorem ambient_mem (s : State) (m : Memory) : ambient (s.setMem m) = ambient s := rfl
@[simp] theorem ambient_status (s : State) (status : ExecStatus) : ambient (s.setStatus status) = ambient s := rfl
@[simp] theorem ambient_reg64 (s : State) (r : Reg) (v : BitVec 64) : ambient (s.writeReg64 r v) = ambient s := by cases r <;> rfl
@[simp] theorem ambient_reg (s : State) (w : Width) (r : Reg) (v : BitVec 64) : ambient (s.writeReg w r v) = ambient s := by simp [State.writeReg]

private theorem supported_ambient (base : Address) (s : State) (i : Instr)
    (supported : supportedKind i = true) : ambient ((userProgram base).evalInst i s) = ambient s := by
  cases i <;> simp only [supportedKind] at supported <;> try contradiction
  all_goals simp only [Program.evalInst, execInstWithSvc]
  all_goals try simp only [execAddSubImm, execMoveWide, execBitfield, execLogicalShift,
    execAddSubShift, execCondSelect, execDataProc1, execDataProc2, execDataProc3, execLogicalImm,
    execLdr, execStr, execLdp, execStp, ambient_reg, ambient_reg64, ambient_advance,
    ambient_setPC, ambient_pstate, ambient_mem, ambient_status]
  all_goals repeat' split <;> simp_all [ambient, State.writeReg, State.writeReg64,
    State.advancePC, State.setPC, State.setPState, State.setMem, State.setStatus]

@[simp] theorem read_kept_write (s : State) (r : Reg) (v : BitVec 64)
    (different : r ≠ .gpr kept) :
    (s.writeReg64 r v).readReg64 (.gpr kept) = s.readReg64 (.gpr kept) := by
  cases r with
  | gpr idx =>
    simp only [Reg.gpr.injEq, ne_eq] at different
    by_cases z : idx = 31#5 <;> simp [State.readReg64, State.writeReg64, RegFile.read, RegFile.write, z, different]
    rw [if_neg (Ne.symm different)]
  | sp => rfl
  | xzr => rfl

@[simp] theorem read_kept_write_width (s : State) (w : Width) (r : Reg) (v : BitVec 64)
    (different : r ≠ .gpr kept) :
    (s.writeReg w r v).readReg64 (.gpr kept) = s.readReg64 (.gpr kept) := by
  exact read_kept_write s r _ different

@[simp] theorem read_kept_advance (s : State) : s.advancePC.readReg64 (.gpr kept) = s.readReg64 (.gpr kept) := rfl
@[simp] theorem read_kept_pc (s : State) (p : Address) : (s.setPC p).readReg64 (.gpr kept) = s.readReg64 (.gpr kept) := rfl
@[simp] theorem read_kept_pstate (s : State) (p : PState) : (s.setPState p).readReg64 (.gpr kept) = s.readReg64 (.gpr kept) := rfl
@[simp] theorem read_kept_mem (s : State) (m : Memory) : (s.setMem m).readReg64 (.gpr kept) = s.readReg64 (.gpr kept) := rfl
@[simp] theorem read_kept_status (s : State) (st : ExecStatus) : (s.setStatus st).readReg64 (.gpr kept) = s.readReg64 (.gpr kept) := rfl
@[simp] theorem read_kept_if (p : Prop) [Decidable p] (a b : State) :
    (if p then a else b).readReg64 (.gpr kept) = if p then a.readReg64 (.gpr kept) else b.readReg64 (.gpr kept) := by split <;> rfl

theorem supported_kept (base : Address) (s : State) (i : Instr)
    (kind : supportedKind i = true) (safe : registerSafe kept i = true) (notLink : kept ≠ 30) :
    ((userProgram base).evalInst i s).readReg64 (.gpr kept) = s.readReg64 (.gpr kept) := by
  cases i <;> simp only [supportedKind] at kind <;> try contradiction
  all_goals simp only [registerSafe, decide_eq_true_eq, Bool.and_eq_true] at safe
  all_goals simp only [Program.evalInst, execInstWithSvc]
  all_goals try simp only [execAddSubImm, execMoveWide, execBitfield, execLogicalShift,
    execAddSubShift, execCondSelect, execDataProc1, execDataProc2, execDataProc3, execLogicalImm,
    execLdr, execStr, execLdp, execStp]
  all_goals repeat' split <;> simp_all only [read_kept_advance, read_kept_pc, read_kept_pstate, read_kept_mem, read_kept_status,
    read_kept_write, read_kept_write_width]
  all_goals try simp only [read_kept_advance, read_kept_pc, read_kept_pstate, read_kept_mem, read_kept_status]
  all_goals try solve | exact read_kept_write _ _ _ safe | exact read_kept_write_width _ _ _ _ safe
  case bl => exact read_kept_write _ _ _ (by intro h; exact notLink (Reg.gpr.inj h).symm)
  case ldr w sz signed rt addr =>
    obtain ⟨destSafe, baseSafe⟩ := safe
    cases addr <;> simp only [AddrMode.baseReg] at baseSafe
    all_goals simp only [evalAddrMode]
    all_goals simp_all only [read_kept_if, ite_self, read_kept_advance, read_kept_status, read_kept_mem, read_kept_write, read_kept_write_width, true_and, and_true]
    all_goals simp only [read_kept_write_width _ _ _ _ destSafe, read_kept_write _ _ _ baseSafe, read_kept_mem, ite_self]
  case str sz rt addr =>
    cases addr <;> simp only [AddrMode.baseReg] at safe
    all_goals simp only [evalAddrMode]
    all_goals simp_all only [read_kept_if, ite_self, read_kept_advance, read_kept_status, read_kept_mem, read_kept_write, read_kept_write_width, true_and, and_true]
    all_goals simp only [read_kept_write _ _ _ safe, read_kept_mem, ite_self]
  case ldp w signed rt rt2 addr =>
    obtain ⟨⟨destSafe, dest2Safe⟩, baseSafe⟩ := safe
    cases addr <;> simp only [AddrMode.baseReg] at baseSafe
    all_goals simp only [evalAddrMode]
    all_goals simp_all only [read_kept_if, ite_self, read_kept_advance, read_kept_status, read_kept_mem, read_kept_write, read_kept_write_width, true_and, and_true]
    all_goals simp only [read_kept_write_width _ _ _ _ dest2Safe, read_kept_write_width _ _ _ _ destSafe, read_kept_write _ _ _ baseSafe, ite_self]
  case stp w rt rt2 addr =>
    cases addr <;> simp only [AddrMode.baseReg] at safe
    all_goals simp only [evalAddrMode]
    all_goals simp_all only [read_kept_if, ite_self, read_kept_advance, read_kept_status, read_kept_mem, read_kept_write, read_kept_write_width, true_and, and_true]
    all_goals simp only [read_kept_write _ _ _ safe, read_kept_mem, ite_self]


private theorem exact_kinds : ∀ i : Slot,
    ((decoded i).map (fun instr => supportedKind instr || decide (instr = .system false 0))).getD false = true :=
  by decide +kernel

private theorem exact_safe : ∀ i : Slot,
    ((decoded i).map (fun instr =>
      registerSafe 18 instr && registerSafe 25 instr && registerSafe 26 instr &&
      registerSafe 27 instr && registerSafe 28 instr)).getD false = true := by decide +kernel

theorem kind_for {i : Slot} {instr : Instr} (decodedInstr : decoded i = some instr)
    (ordinary : instr ≠ .system false 0) : supportedKind instr = true := by
  have kind := exact_kinds i
  simpa only [decodedInstr, Option.map_some, Option.getD_some, decide_eq_false ordinary, Bool.or_false]
    using kind

private theorem safe_for {i : Slot} {instr : Instr} (found : decoded i = some instr)
    {r : BitVec 5} (kept : r = 18 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28) :
    registerSafe r instr = true := by
  have check := exact_safe i
  rw [found] at check
  simp only [Option.map_some, Option.getD_some, Bool.and_eq_true] at check
  rcases kept with rfl | rfl | rfl | rfl | rfl
  · exact check.1.1.1.1
  · exact check.1.1.1.2
  · exact check.1.1.2
  · exact check.1.2
  · exact check.2

private theorem ambient_clock {c s t trace} (checked : Discv5.ShellNow.ARM64.Linux.Entry s)
    (run : Discv5.ShellNow.ARM64.Linux.Returned s.pc (continuation s) c s trace t) :
    ambient t = ambient s := by
  have same := (ARM64.Linux.discv5_shell_now.equal.effects c s t trace checked run).1
  unfold Discv5.ShellNow.ARM64.Linux.Effects at same
  have erased := congrArg ambient same
  exact erased

private theorem ambient_endpoint {s t trace} (checked : Discv5.ShellEndpoint.ARM64.Entry .linux s)
    (run : Discv5.ShellEndpoint.ARM64.Completed .linux s.pc (continuation s) s trace t) :
    ambient t = ambient s := by
  have same := ARM64.Linux.discv5_shell_endpoint.equal.effects s t trace checked run
  unfold Discv5.ShellEndpoint.ARM64.EnvironmentalFrame at same
  have erased := congrArg ambient same
  exact erased

theorem Replay.ambient {owner s t trace effects} (run : Replay owner s trace effects t) :
    ambient t = ambient s := by
  induction run with
  | done => rfl
  | ordinary i instr fetched live user loan step tail ih =>
    rw [← step] at ih
    exact ih.trans (supported_ambient owner.pc _ instr (kind_for fetched.2.2.1 user))
  | clock c pc live link stack checked child tail ih =>
    exact ih.trans (ambient_clock checked child)
  | endpoint pc live link stack checked source target child tail ih =>
    rw [← pc, ← link] at child
    exact ih.trans (ambient_endpoint checked child)
  | poll c fetched live number loan tail ih => exact ih
  | receive c fetched live number loan tail ih => exact ih

theorem Replay.keptReg {owner s t trace effects r} (run : Replay owner s trace effects t)
    (kept : r = 18 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28) :
    t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  have excludes : r ≠ 0 ∧ r ≠ 1 ∧ r ≠ 8 ∧ r ≠ 9 ∧ r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 13 ∧ r ≠ 30 := by
    rcases kept with rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨h0, h1, h8, h9, h10, h11, h12, h13, h30⟩ := excludes
  induction run with
  | done => rfl
  | ordinary i instr fetched live user loan step tail ih =>
    rw [← step] at ih
    exact ih.trans (supported_kept owner.pc _ instr (kind_for fetched.2.2.1 user)
      (safe_for fetched.2.2.1 kept) h30)
  | clock c pc live link stack checked child tail ih =>
    exact ih.trans (by
      have same := (ARM64.Linux.discv5_shell_now.equal.abi c _ _ _ checked child).2.2.2
        r h0 h1 h8 h9 h10 h11
      simp only [State.readReg64, same])
  | endpoint pc live link stack checked source target child tail ih =>
    rw [← pc, ← link] at child
    exact ih.trans (by
      have same := (ARM64.Linux.discv5_shell_endpoint.equal.abi _ _ _ checked child).2.2.2
        r h0 h9 h10 h11 h12 h13
      simp only [State.readReg64, same])
  | poll c fetched live number loan tail ih =>
    exact ih.trans (by simp only [returnFromTrap, read_kept_advance, read_kept_write _ _ _
      (show Reg.x0 ≠ .gpr r by intro eq; exact h0 (Reg.gpr.inj eq).symm), read_kept_mem])
  | receive c fetched live number loan tail ih =>
    exact ih.trans (by simp only [returnFromTrap, read_kept_advance, read_kept_write _ _ _
      (show Reg.x0 ≠ .gpr r by intro eq; exact h0 (Reg.gpr.inj eq).symm), read_kept_mem])

end Discv5.ShellReceive.ARM64.Linux
