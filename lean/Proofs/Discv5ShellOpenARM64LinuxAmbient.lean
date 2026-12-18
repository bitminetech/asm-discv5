import Proofs.Discv5ShellOpenARM64LinuxDeterminism
import Proofs.Discv5ShellReceiveARM64LinuxAmbient

namespace Discv5.ShellOpen.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.ARM64.Linux (supportedKind registerSafe ambient ambient_reg ambient_reg64
  ambient_advance ambient_setPC ambient_pstate ambient_mem ambient_status supported_kept
  read_kept_advance read_kept_write read_kept_mem)

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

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

private theorem ambient_sockaddr {s t trace} (checked : Discv5.ShellSockaddr.ARM64.Entry .linux s)
    (run : Discv5.ShellSockaddr.ARM64.Completed .linux s.pc (continuation s) s trace t) :
    ambient t = ambient s := by
  have same := ARM64.Linux.discv5_shell_sockaddr.equal.effects s t trace checked run
  unfold Discv5.ShellSockaddr.ARM64.EnvironmentalFrame at same
  have erased := congrArg ambient same
  exact erased

private theorem ambient_endpoint {s t trace} (checked : Discv5.ShellEndpoint.ARM64.Entry .linux s)
    (run : Discv5.ShellEndpoint.ARM64.Completed .linux s.pc (continuation s) s trace t) :
    ambient t = ambient s := by
  have same := ARM64.Linux.discv5_shell_endpoint.equal.effects s t trace checked run
  unfold Discv5.ShellEndpoint.ARM64.EnvironmentalFrame at same
  have erased := congrArg ambient same
  exact erased

theorem Replay.ambient {owner s t trace effects c} (run : Replay owner c s trace effects t) :
    ambient t = ambient s := by
  induction run with
  | done => rfl
  | ordinary i instr fetched live user loan step tail ih =>
    rw [← step] at ih
    exact ih.trans (supported_ambient owner.pc _ instr (kind_for fetched.2.2.1 user))
  | endpoint pc live link stack checked source target child tail ih =>
    exact ih.trans (ambient_endpoint checked child)
  | sockaddr pc live link stack checked source target child tail ih =>
    exact ih.trans (ambient_sockaddr checked child)
  | trap op fetched live loan tail ih => exact ih

theorem Replay.keptReg {owner s t trace effects c r} (run : Replay owner c s trace effects t)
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
  | endpoint pc live link stack checked source target child tail ih =>
    exact ih.trans (by
      have same := (ARM64.Linux.discv5_shell_endpoint.equal.abi _ _ _ checked child).2.2.2
        r h0 h9 h10 h11 h12 h13
      simp only [State.readReg64, same])
  | sockaddr pc live link stack checked source target child tail ih =>
    exact ih.trans (by
      have same := (ARM64.Linux.discv5_shell_sockaddr.equal.abi _ _ _ checked child).2.2.2
        r h0 h9 h10 h11 h12
      simp only [State.readReg64, same])
  | trap op fetched live loan tail ih =>
    exact ih.trans (by simp only [resume, read_kept_advance, read_kept_write _ _ _
      (show Reg.x0 ≠ .gpr r by intro eq; exact h0 (Reg.gpr.inj eq).symm), read_kept_mem])

end Discv5.ShellOpen.ARM64.Linux
