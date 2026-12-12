import Proofs.Discv5ShellReceiveARM64WindowsWinsock
import Proofs.Discv5ShellReceiveARM64WindowsIdle

namespace Discv5.ShellReceive.ARM64.Windows

open Arm64 Discv5.Baseline Discv5.ShellReceive.WindowsBoundary
open Discv5.ShellSockaddr.ARM64 (observe)
open Discv5.ShellNow.ARM64.System (Completion)

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

theorem publish_native_error {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s)
    (live : s.status = .Running) (sp : s.sp = localBase owner)
    (pc : s.pc = pcAt owner.pc ⟨65, by decide⟩)
    (output : s.readReg64 (.gpr 21) = (event owner).base) (saved : SavedRegisters owner s)
    (error : UInt32) (valid : validError .windows error) (registers : Completion) :
    ∃ out trace, Replay api owner socket s (some error) trace [.lastError error registers] out none ∧
      trace.length = 18 ∧ Returned owner out ∧ out.mem.read64 (event owner).base = 24 ∧
      out.mem.read64 ((event owner).base + 8) = 8 ∧
      out.mem.read64 ((event owner).base + 16) = error.toBitVec.zeroExtend 64 := by
  let child := Winsock.error.enterThunk owner s
  let apiState := Winsock.error.apiState owner child api
  obtain ⟨callTrace, call, callSize, apiLive, atApi, link, apiSP, apiFrame⟩ :=
    winsock_call (pending := some error) entry stable .error live pc
  let ret := nativeReturn registers error.toBitVec apiState.mem apiState
  have systemStep : Replay api owner socket apiState (some error)
      [.lastError apiState.pc] [.lastError error registers] ret none :=
    .lastError registers error valid apiLive atApi link (apiSP.trans sp) (.done _ _)
  have retLive : ret.status = .Running := apiLive
  have retPC : ret.pc = pcAt owner.pc ⟨66, by decide⟩ := link
  have retSP : ret.sp = localBase owner := apiSP.trans sp
  have retOutput : ret.readReg64 (.gpr 21) = (event owner).base := output
  let next := (ret.writeReg64 (.gpr 23) (error.toBitVec.zeroExtend 64)).advancePC
  let instr := Instr.logicalShift .W32 .ORR (.gpr 23) .xzr .x0 .LSL 0
  have effect : (program owner.pc).evalInst instr ret = next := by
    have mov (u : State) : (program owner.pc).evalInst instr u =
        (u.writeReg64 (.gpr 23) ((u.readReg64 .x0).truncate 32 |>.zeroExtend 64)).advancePC := by
      simp [instr, Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift32,
        State.readReg, State.readReg32, State.readReg64, State.writeReg, State.writeReg64, RegFile.read,
        RegFile.write, State.advancePC]
    have low : (ret.readReg64 .x0).truncate 32 = error.toBitVec := by
      change ((registers.scratch 0).extractLsb' 32 32 ++ error.toBitVec).truncate 32 = _
      generalize (registers.scratch 0).extractLsb' 32 32 = hi
      generalize error.toBitVec = lo
      bv_decide
    rw [mov, low]
  have retFrame : Frame owner ret := frame_same_memory rfl apiFrame
  obtain ⟨movTrace, mov, movSize⟩ := arithmetic_step entry retFrame retLive ⟨66, by decide⟩ retPC
    (instr := instr) (by decide +kernel) (by constructor <;> simp [instr, observe]) effect
  have advance (u : State) (value : Address) :
      ((u.writeReg64 (.gpr 23) value).advancePC).pc = u.pc + 4#64 := rfl
  have nextPC : next.pc = pcAt owner.pc ⟨67, by decide⟩ := by
    rw [show next.pc = ret.pc + 4#64 from advance ret _, retPC]
    simp [pcAt, BitVec.add_assoc]
  have same (u : State) (value : Address) :
      ((u.writeReg64 (.gpr 23) value).advancePC).mem = u.mem := rfl
  have nextFrame : Frame owner next := frame_same_memory (same ret _).symm retFrame
  have nextSaved : SavedRegisters owner next := by
    simp only [SavedRegisters]
    exact saved
  have other (u : State) (value : Address) :
      ((u.writeReg64 (.gpr 23) value).advancePC).readReg64 (.gpr 21) = u.readReg64 (.gpr 21) := rfl
  have result (u : State) (value : Address) :
      ((u.writeReg64 (.gpr 23) value).advancePC).readReg64 (.gpr 23) = value := rfl
  have nextOutput : next.readReg64 (.gpr 21) = (event owner).base := (other ret _).trans retOutput
  have nextError : next.readReg64 (.gpr 23) = error.toBitVec.zeroExtend 64 := result ret _
  have invariant (u : State) (value : Address) :
      ((u.writeReg64 (.gpr 23) value).advancePC).status = u.status ∧
      ((u.writeReg64 (.gpr 23) value).advancePC).sp = u.sp := ⟨rfl, rfl⟩
  have nextLive : next.status = .Running := (invariant ret _).1.trans retLive
  have nextSP : next.sp = localBase owner := (invariant ret _).2.trans retSP
  obtain ⟨out, closeTrace, close, closeSize, returned, _, size, kind, value⟩ :=
    publish_idle_and_return entry nextFrame nextLive nextOutput
      nextPC nextSaved nextSP
  rw [nextOutput] at size kind
  rw [nextOutput, nextError] at value
  exact ⟨out, _, (((call.append systemStep).append mov).append close),
    by simp [callSize, movSize, closeSize], returned, size, kind, value⟩

end Discv5.ShellReceive.ARM64.Windows
