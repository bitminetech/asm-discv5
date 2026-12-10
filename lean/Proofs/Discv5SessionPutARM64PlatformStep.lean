import Proofs.Discv5SessionPutARM64MachineState
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
set_option linter.unusedSimpArgs false

@[simp] theorem safe_write18 (s : State) (r : Reg) (v : BitVec 64)
    (h : (r != .gpr 18) = true) :
    (s.writeReg64 r v).readReg64 (.gpr 18) = s.readReg64 (.gpr 18) := by
  cases r with
  | gpr idx =>
    have ne : idx ≠ 18#5 := by
      intro eq
      subst idx
      cases h
    simp [State.writeReg64, State.readReg64, RegFile.read, RegFile.write, Ne.symm ne]
    split <;> simp [Ne.symm ne]
  | sp => rfl
  | xzr => rfl

@[simp] theorem safe_write_width18 (s : State) (w : Width) (r : Reg) (v : BitVec 64)
    (h : (r != .gpr 18) = true) :
    (s.writeReg w r v).readReg64 (.gpr 18) = s.readReg64 (.gpr 18) := by
  exact safe_write18 s r _ h

@[simp] theorem read18_setPC (s : State) (v : Address) : (s.setPC v).readReg64 (.gpr 18) = s.readReg64 (.gpr 18) := rfl
@[simp] theorem read18_advance (s : State) : s.advancePC.readReg64 (.gpr 18) = s.readReg64 (.gpr 18) := rfl
@[simp] theorem read18_status (s : State) (v : ExecStatus) : (s.setStatus v).readReg64 (.gpr 18) = s.readReg64 (.gpr 18) := rfl
@[simp] theorem read18_mem (s : State) (v : Memory) : (s.setMem v).readReg64 (.gpr 18) = s.readReg64 (.gpr 18) := rfl
@[simp] theorem read18_pstate (s : State) (v : PState) : (s.setPState v).readReg64 (.gpr 18) = s.readReg64 (.gpr 18) := rfl

@[simp] theorem safe_lr18 (s : State) (v : BitVec 64) :
    (s.writeReg64 .lr v).readReg64 (.gpr 18) = s.readReg64 (.gpr 18) := safe_write18 s .lr v (by decide)

@[simp] theorem read18_if (p : Prop) [Decidable p] (a b : State) :
    (if p then a else b).readReg64 (.gpr 18) = if p then a.readReg64 (.gpr 18) else b.readReg64 (.gpr 18) := by split <;> rfl

theorem stable18_effect (base : Address) (s : State) (i : Instr)
    (safe : stable18 i = true) :
    ((program base).evalInst i s).readReg64 (.gpr 18) = s.readReg64 (.gpr 18) := by
  cases i <;> simp only [stable18, Bool.and_eq_true] at safe <;> try contradiction
  case ldr w sz signed rt m =>
    cases m <;> simp only [stable18Mode] at safe
    all_goals simp only [Program.evalInst,execInstWithSvc]
    all_goals try simp only [execAddSubImm,execMoveWide,execBitfield,execLogicalShift,
      execAddSubShift,execCondSelect,execDataProc2,execDataProc3,execLdr,execStr,execLdp,execStp,evalAddrMode]
    all_goals simp_all only [read18_if,ite_self,read18_advance,read18_setPC,read18_status,read18_mem,read18_pstate,safe_write18,safe_write_width18,safe_lr18, Bool.and_eq_true, true_and, and_true]
    all_goals try (repeat' split <;> simp_all only [read18_advance,read18_setPC,read18_status,read18_mem,read18_pstate,safe_write18,safe_write_width18,safe_lr18, Bool.and_eq_true, true_and, and_true])
  case str sz rt m =>
    cases m <;> simp only [stable18Mode] at safe
    all_goals simp only [Program.evalInst,execInstWithSvc]
    all_goals try simp only [execAddSubImm,execMoveWide,execBitfield,execLogicalShift,
      execAddSubShift,execCondSelect,execDataProc2,execDataProc3,execLdr,execStr,execLdp,execStp,evalAddrMode]
    all_goals simp_all only [read18_if,ite_self,read18_advance,read18_setPC,read18_status,read18_mem,read18_pstate,safe_write18,safe_write_width18,safe_lr18, Bool.and_eq_true, true_and, and_true]
    all_goals try (repeat' split <;> simp_all only [read18_advance,read18_setPC,read18_status,read18_mem,read18_pstate,safe_write18,safe_write_width18,safe_lr18, Bool.and_eq_true, true_and, and_true])
  case ldp w signed rt1 rt2 m =>
    cases m <;> simp only [stable18Mode] at safe
    all_goals simp only [Program.evalInst,execInstWithSvc]
    all_goals try simp only [execAddSubImm,execMoveWide,execBitfield,execLogicalShift,
      execAddSubShift,execCondSelect,execDataProc2,execDataProc3,execLdr,execStr,execLdp,execStp,evalAddrMode]
    all_goals simp_all only [read18_if,ite_self,read18_advance,read18_setPC,read18_status,read18_mem,read18_pstate,safe_write18,safe_write_width18,safe_lr18, Bool.and_eq_true, true_and, and_true]
    all_goals try (repeat' split <;> simp_all only [read18_advance,read18_setPC,read18_status,read18_mem,read18_pstate,safe_write18,safe_write_width18,safe_lr18, Bool.and_eq_true, true_and, and_true])
  case stp w rt1 rt2 m =>
    cases m <;> simp only [stable18Mode] at safe
    all_goals simp only [Program.evalInst,execInstWithSvc]
    all_goals try simp only [execAddSubImm,execMoveWide,execBitfield,execLogicalShift,
      execAddSubShift,execCondSelect,execDataProc2,execDataProc3,execLdr,execStr,execLdp,execStp,evalAddrMode]
    all_goals simp_all only [read18_if,ite_self,read18_advance,read18_setPC,read18_status,read18_mem,read18_pstate,safe_write18,safe_write_width18,safe_lr18, Bool.and_eq_true, true_and, and_true]
    all_goals try (repeat' split <;> simp_all only [read18_advance,read18_setPC,read18_status,read18_mem,read18_pstate,safe_write18,safe_write_width18,safe_lr18, Bool.and_eq_true, true_and, and_true])
  all_goals simp only [Program.evalInst,execInstWithSvc]
  all_goals try simp only [execAddSubImm,execMoveWide,execBitfield,execLogicalShift,
      execAddSubShift,execCondSelect,execDataProc2,execDataProc3,execLdr,execStr,execLdp,execStp,evalAddrMode]
  all_goals simp_all only [read18_if,ite_self,read18_advance,read18_setPC,read18_status,read18_mem,read18_pstate,safe_write18,safe_write_width18,safe_lr18, Bool.and_eq_true, true_and, and_true]
  all_goals try (repeat' split <;> simp_all only [read18_advance,read18_setPC,read18_status,read18_mem,read18_pstate,safe_write18,safe_write_width18,safe_lr18, Bool.and_eq_true, true_and, and_true])


theorem PatchClassified.platform18 {base stop : Address} {s t : State} {events : List Access}
    (run : PatchClassified base stop s events t) :
    t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18) := by
  induction run with
  | done => rfl
  | @next current final i trace live away fetch member supported agree rest ih =>
    exact ih.trans (stable18_effect base current i (linked_stable18 i member))

end Discv5.SessionPut.ARM64
