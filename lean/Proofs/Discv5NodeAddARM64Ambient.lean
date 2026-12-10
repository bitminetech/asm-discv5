import Proofs.Discv5NodeAddARM64LoanRetire
import Proofs.Discv5NodeAddARM64X18

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def ambient (s : State) : State :=
  {s with pc := 0, sp := 0, regs := RegFile.empty, mem := Memory.empty, pstate := PState.zero, status := .Running}

@[simp] theorem ambient_setPC (s : State) (pc : Address) : ambient (s.setPC pc) = ambient s := rfl
@[simp] theorem ambient_advance (s : State) : ambient s.advancePC = ambient s := rfl
@[simp] theorem ambient_pstate (s : State) (p : PState) : ambient (s.setPState p) = ambient s := rfl
@[simp] theorem ambient_mem (s : State) (m : Memory) : ambient (s.setMem m) = ambient s := rfl
@[simp] theorem ambient_status (s : State) (status : ExecStatus) : ambient (s.setStatus status) = ambient s := rfl
@[simp] theorem ambient_reg64 (s : State) (r : Reg) (v : BitVec 64) : ambient (s.writeReg64 r v) = ambient s := by cases r <;> rfl
@[simp] theorem ambient_reg (s : State) (w : Width) (r : Reg) (v : BitVec 64) : ambient (s.writeReg w r v) = ambient s := by simp [State.writeReg]

theorem supported_ambient (base : Address) (s : State) (i : Instr)
    (supported : supportedInstruction i = true) : ambient ((program base).evalInst i s) = ambient s := by
  have supported := (Bool.and_eq_true_iff.mp supported).1
  cases i <;> simp only [supportedKind] at supported <;> try contradiction
  all_goals simp only [Program.evalInst, execInstWithSvc]
  all_goals try simp only [execAddSubImm, execMoveWide, execBitfield, execLogicalShift,
    execAddSubShift, execCondSelect, execDataProc1, execDataProc2, execDataProc3, execLogicalImm,
    execLdr, execStr, execLdp, execStp, ambient_reg, ambient_reg64, ambient_advance,
    ambient_setPC, ambient_pstate, ambient_mem, ambient_status]
  all_goals repeat' split <;> simp_all [ambient, State.writeReg, State.writeReg64,
    State.advancePC, State.setPC, State.setPState, State.setMem, State.setStatus]

theorem LoanRetires.ambient {initial : State} {base stop : Address} {n : Nat} {s t : State}
    (run : LoanRetires initial base stop n s t) : ambient t = ambient s := by
  induction run with
  | done => rfl
  | next i live away fetch loan localEffect supported tail ih =>
    exact ih.trans (supported_ambient base _ i supported)

theorem LoanRetires.x18 {initial : State} {base stop : Address} {n : Nat} {s t : State}
    (run : LoanRetires initial base stop n s t) : t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18) := by
  induction run with
  | done => rfl
  | next i live away fetch loan localEffect supported tail ih =>
    exact ih.trans (supported_x18 base _ i supported)

theorem native_first_return_x18 {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (run : StepsUntil (program s.pc) (fun st => st.pc = continuation s) s u)
    (returned : u.pc = continuation s) : u.readReg64 (.gpr 18) = s.readReg64 (.gpr 18) := by
  obtain ⟨events, executed⟩ := native_first_return_spec entry children run returned
  have loans := native_replay_prefix_data_loaned entry children executed.completed.1
  exact (executed.completed.1.loanRetires children (executed.completed.1.events_away entry children) loans).x18

theorem native_first_return_ambient {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (run : StepsUntil (program s.pc) (fun st => st.pc = continuation s) s u)
    (returned : u.pc = continuation s) :
    Discv5.NodeFind.ARM64.keptMachine u = Discv5.NodeFind.ARM64.keptMachine s := by
  obtain ⟨events, executed⟩ := native_first_return_spec entry children run returned
  have loans := native_replay_prefix_data_loaned entry children executed.completed.1
  have native := executed.completed.1.loanRetires children (executed.completed.1.events_away entry children) loans
  have ambientEq := native.ambient
  have live := executed.completed.2.2
  have entryLive := entry.running
  simpa [ambient, Discv5.NodeFind.ARM64.keptMachine, live, entryLive] using ambientEq

end Discv5.NodeAdd.ARM64
