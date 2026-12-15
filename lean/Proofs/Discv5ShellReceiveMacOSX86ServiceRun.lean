import Proofs.Discv5ShellReceiveMacOSX86PollRecord

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Discv5.ShellReceive.MacOS.Imports (Image intelImages)
open Discv5.ShellReceive.MacOSWait (WaitPlan)
open Discv5.ShellClose.X86_64.MacOS (ripJump)

def beforeService (i : Image UInt8) (u : Cpu) := step (importedCall i) u

def serviceState (i : Image UInt8) (exports : String → Val) (u : Cpu) :=
  (beforeService i u).setRip (exports i.symbol)

def ServiceRun (s u : Cpu) (exports : String → Val) (i : Image UInt8) (api : Cpu) : Prop :=
  Segment s.rip (continuation s) u [observe u (importedCall i)] (beforeService i u) ∧
  ImportedExec s.rip i (beforeService i u) (stubTrace (beforeService i u) i) api ∧
  api.rip = exports i.symbol

structure ServiceLoans (s u : Cpu) (exports : String → Val) (i : Image UInt8) : Prop where
  stable : Stable s exports u.mem
  active : u.ms = none
  pc : u.rip = s.rip + BitVec.ofNat 64 i.callOffset
  away : u.rip ≠ continuation s
  target : canonical (rebaseAddress s.rip i.trampoline) = true
  separate : ImportDisjoint s.rip (u.regs.rsp - 8)
  stack : Excludes s (WordApart (u.regs.rsp - 8))

theorem service_call {s u : Cpu} {exports : String → Val} {i : Image UInt8}
    (member : i ∈ intelImages) (normal : i.callOffset ≠ 937)
    (loans : ServiceLoans s u exports i) :
    let api := serviceState i exports u
    ServiceRun s u exports i api ∧ Stable s exports api.mem ∧
      api.mem = u.mem.writeSize .q (u.regs.rsp - 8) (importLink s.rip i) ∧
      api.regs = {u.regs with rsp := u.regs.rsp - 8} ∧ api.flags.df = u.flags.df ∧
      api.mem.readSize .q api.regs.rsp = importLink s.rip i ∧ api.ms = none := by
  obtain ⟨call, enter, name, live, _⟩ := invocation_transfer member loans.stable.image
    loans.stable.imports loans.target loans.separate loans.pc loans.active loans.away
  refine ⟨⟨call, enter, name⟩, ?_, ?_, ?_, ?_, ?_, live⟩
  all_goals
    rw [serviceState, beforeService, import_execution s.rip i u loans.active loans.pc loans.target,
      if_neg normal]
  · exact loans.stable.preserved loans.stack fun _ h => h.read _ _
  · rfl
  · rfl
  · rfl
  · exact Discv5.Bucket.X86_64.read_write_word _ _ _

theorem service_return {s u : Cpu} {exports : String → Val} {i : Image UInt8}
    (member : i ∈ intelImages) (normal : i.callOffset ≠ 937)
    (loans : ServiceLoans s u exports i) (volatile : NativeVolatile) (reply : Return) :
    let t := resume (serviceState i exports u) volatile reply
    t.rip = importLink s.rip i ∧ t.regs.rsp = u.regs.rsp ∧ t.ms = none ∧
      t.regs.rax = reply.value ∧ t.mem = reply.memory ∧ t.regs.rbx = u.regs.rbx ∧
      t.regs.rbp = u.regs.rbp ∧ t.regs.r12 = u.regs.r12 ∧ t.regs.r13 = u.regs.r13 ∧
      t.regs.r14 = u.regs.r14 ∧ t.regs.r15 = u.regs.r15 ∧ t.flags.df = u.flags.df := by
  obtain ⟨_, _, _, regs, df, ret, live⟩ := service_call member normal loans
  refine ⟨ret, ?_, live, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, df⟩
  all_goals simp only [resume, nativeReturn, regs]
  exact BitVec.sub_add_cancel _ _

end Discv5.ShellReceive.MacOS.X86_64
