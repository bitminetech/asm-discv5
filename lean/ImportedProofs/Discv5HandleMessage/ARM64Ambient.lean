import ImportedProofs.Discv5HandleMessage.ARM64MoveResult
import RlpProofs.ARM64.DecodeScheduled

namespace Discv5.HandleMessage.ARM64
open Arm64
open Rlp.ARM64 (ProtectedRetirement ProtectedPath instructionClass)
open SendMessage (Word)
set_option maxRecDepth 30000
set_option maxHeartbeats 1800000

private def ambient (s : State) := (s.fpsr,s.tpidrEl0)

@[local simp] private theorem ambient_setPC (s : State) (pc : Word) : ambient (s.setPC pc) = ambient s := rfl
@[local simp] private theorem ambient_advance (s : State) : ambient s.advancePC = ambient s := rfl
@[local simp] private theorem ambient_pstate (s : State) (p : PState) : ambient (s.setPState p) = ambient s := rfl
@[local simp] private theorem ambient_mem (s : State) (m : Memory) : ambient (s.setMem m) = ambient s := rfl
@[local simp] private theorem ambient_status (s : State) (status : ExecStatus) : ambient (s.setStatus status) = ambient s := rfl
@[local simp] private theorem ambient_reg64 (s : State) (r : Reg) (v : BitVec 64) : ambient (s.writeReg64 r v) = ambient s := by cases r <;> rfl
@[local simp] private theorem ambient_reg (s : State) (w : Width) (r : Reg) (v : BitVec 64) : ambient (s.writeReg w r v) = ambient s := by simp [State.writeReg]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
private theorem supported_ambient (prog : Program) (s : State) (i : Instr)
    (supported : instructionClass i = true) : ambient (prog.evalInst i s) = ambient s := by
  cases i
  all_goals try (change false = true at supported; contradiction)
  all_goals clear supported
  all_goals simp only [Program.evalInst,execInstWithSvc,execAddSubImm,execMoveWide,execBitfield,
    execLogicalShift,execAddSubShift,execCondSelect,execDataProc1,execDataProc2,
    execLdr,execStr,execLdp,execStp,ambient_reg,ambient_reg64,ambient_advance,
    ambient_setPC,ambient_pstate,ambient_mem,ambient_status]
  all_goals repeat' first | split | (simp only [Bool.not_eq_true,ambient_reg,ambient_reg64,
    ambient_advance,ambient_setPC,ambient_pstate,ambient_mem,ambient_status])

theorem retirement_platform {P : Word → Prop} {base : Word} {s t : State} {inst : Instr}
    (step : ProtectedRetirement P base s inst t) :
    t.fpsr = s.fpsr ∧ t.tpidrEl0 = s.tpidrEl0 := by
  obtain ⟨decoded,run,live⟩ := Rlp.ARM64.retire_sound step.retired
  have next : (Rlp.ARM64.program base).evalInst inst s = t := by
    cases run with
    | exec _ other => rw [Option.some.inj (decoded.symm.trans other)]
    | halt_unmapped _ _ _ => exact ExecStatus.noConfusion live
    | extern _ hooked _ _ => simp [Rlp.ARM64.program_no_hooks] at hooked
    | extern_fault _ hooked _ => simp [Rlp.ARM64.program_no_hooks] at hooked
  subst t
  have same := supported_ambient (Rlp.ARM64.program base) s inst step.classOK
  exact Prod.mk.inj same

theorem path_platform {P : Word → Prop} {base ret : Word} {s t : State}
    {events : List Rlp.Baseline.Event} (path : ProtectedPath P base ret s events t) :
    t.fpsr = s.fpsr ∧ t.tpidrEl0 = s.tpidrEl0 := by
  induction path with
  | finish step _ => exact retirement_platform step
  | more step _ _ ih =>
    have first := retirement_platform step
    exact ⟨ih.1.trans first.1,ih.2.trans first.2⟩

end Discv5.HandleMessage.ARM64
