import Models.Discv5NodeAddARM64Contract

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

@[simp] theorem read_x18_write (s : State) (r : Reg) (v : BitVec 64)
    (different : r ≠ .gpr 18) :
    (s.writeReg64 r v).readReg64 (.gpr 18) = s.readReg64 (.gpr 18) := by
  cases r with
  | gpr idx =>
    simp only [Reg.gpr.injEq, ne_eq] at different
    by_cases z : idx = 31#5 <;> simp [State.readReg64, State.writeReg64, RegFile.read, RegFile.write, z, different]
    intro h
    exact (different h.symm).elim
  | sp => rfl
  | xzr => rfl

@[simp] theorem read_x18_write_width (s : State) (w : Width) (r : Reg) (v : BitVec 64)
    (different : r ≠ .gpr 18) :
    (s.writeReg w r v).readReg64 (.gpr 18) = s.readReg64 (.gpr 18) := by
  exact read_x18_write s r _ different

@[simp] theorem read_x18_advance (s : State) : s.advancePC.readReg64 (.gpr 18) = s.readReg64 (.gpr 18) := rfl
@[simp] theorem read_x18_pc (s : State) (p : Address) : (s.setPC p).readReg64 (.gpr 18) = s.readReg64 (.gpr 18) := rfl
@[simp] theorem read_x18_pstate (s : State) (p : PState) : (s.setPState p).readReg64 (.gpr 18) = s.readReg64 (.gpr 18) := rfl
@[simp] theorem read_x18_mem (s : State) (m : Memory) : (s.setMem m).readReg64 (.gpr 18) = s.readReg64 (.gpr 18) := rfl
@[simp] theorem read_x18_status (s : State) (st : ExecStatus) : (s.setStatus st).readReg64 (.gpr 18) = s.readReg64 (.gpr 18) := rfl
@[simp] theorem read_x18_if (p : Prop) [Decidable p] (a b : State) :
    (if p then a else b).readReg64 (.gpr 18) = if p then a.readReg64 (.gpr 18) else b.readReg64 (.gpr 18) := by split <;> rfl

theorem supported_x18 (base : Address) (s : State) (i : Instr)
    (supported : supportedInstruction i = true) :
    ((program base).evalInst i s).readReg64 (.gpr 18) = s.readReg64 (.gpr 18) := by
  have kind := (Bool.and_eq_true_iff.mp supported).1
  have safe := (Bool.and_eq_true_iff.mp supported).2
  cases i <;> simp only [supportedKind] at kind <;> try contradiction
  all_goals simp only [x18Safe, decide_eq_true_eq, Bool.and_eq_true] at safe
  all_goals simp only [Program.evalInst, execInstWithSvc]
  all_goals try simp only [execAddSubImm, execMoveWide, execBitfield, execLogicalShift,
    execAddSubShift, execCondSelect, execDataProc1, execDataProc2, execDataProc3, execLogicalImm,
    execLdr, execStr, execLdp, execStp]
  all_goals repeat' split <;> simp_all only [read_x18_advance, read_x18_pc, read_x18_pstate, read_x18_mem, read_x18_status,
    read_x18_write, read_x18_write_width]
  all_goals try simp only [read_x18_advance, read_x18_pc, read_x18_pstate, read_x18_mem, read_x18_status]
  all_goals try solve | exact read_x18_write _ _ _ safe | exact read_x18_write_width _ _ _ _ safe
  case bl => exact read_x18_write _ _ _ (by decide)
  case ldr w sz signed rt addr =>
    obtain ⟨destSafe, baseSafe⟩ := safe
    cases addr <;> simp only [AddrMode.baseReg] at baseSafe
    all_goals simp only [evalAddrMode]
    all_goals simp_all only [read_x18_if, ite_self, read_x18_advance, read_x18_status, read_x18_mem, read_x18_write, read_x18_write_width, true_and, and_true]
    all_goals simp only [read_x18_write_width _ _ _ _ destSafe, read_x18_write _ _ _ baseSafe, read_x18_mem, ite_self]
  case str sz rt addr =>
    cases addr <;> simp only [AddrMode.baseReg] at safe
    all_goals simp only [evalAddrMode]
    all_goals simp_all only [read_x18_if, ite_self, read_x18_advance, read_x18_status, read_x18_mem, read_x18_write, read_x18_write_width, true_and, and_true]
    all_goals simp only [read_x18_write _ _ _ safe, read_x18_mem, ite_self]
  case ldp w signed rt rt2 addr =>
    obtain ⟨⟨destSafe, dest2Safe⟩, baseSafe⟩ := safe
    cases addr <;> simp only [AddrMode.baseReg] at baseSafe
    all_goals simp only [evalAddrMode]
    all_goals simp_all only [read_x18_if, ite_self, read_x18_advance, read_x18_status, read_x18_mem, read_x18_write, read_x18_write_width, true_and, and_true]
    all_goals simp only [read_x18_write_width _ _ _ _ dest2Safe, read_x18_write_width _ _ _ _ destSafe, read_x18_write _ _ _ baseSafe, ite_self]
  case stp w rt rt2 addr =>
    cases addr <;> simp only [AddrMode.baseReg] at safe
    all_goals simp only [evalAddrMode]
    all_goals simp_all only [read_x18_if, ite_self, read_x18_advance, read_x18_status, read_x18_mem, read_x18_write, read_x18_write_width, true_and, and_true]
    all_goals simp only [read_x18_write _ _ _ safe, read_x18_mem, ite_self]

end Discv5.NodeAdd.ARM64
