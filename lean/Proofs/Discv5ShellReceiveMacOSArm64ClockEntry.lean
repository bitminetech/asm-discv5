import Proofs.Discv5ShellReceiveMacOSArm64SaveRun
import Proofs.Discv5ShellReceiveMacOSArm64LocalCalls

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)


set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Now
open Discv5.ShellNow.ARM64.System

def childState (s : State) :=
  (linkedProgram s.pc).evalInst (.bl LocalCall.now.displacement) (entryState s)

theorem clock_entry {s : State} {stop api : Address} (c : Completion)
    (image : Loaded Linked.words s.pc s.mem) (space : SaveSpace s.pc s)
    (aligned : s.spAligned = true) (frame : s.mem.canWrite (s.sp - 272) 272 = true)
    (live : s.status = .Running) (outside : ∀ i : Slot, sitePC s.pc i.val ≠ stop)
    (entry : Entry .macos api (childState s)) :
    ∃ t path trace,
      Segment s.pc stop s path (childState s) ∧ path.length = 9 ∧
      Returned .macos (LocalCall.now.target s.pc) api (LocalCall.now.link s.pc) c
        (childState s) trace t ∧
      (∀ obs ∈ trace, Granted .macos api (childState s) obs) ∧ trace.length ≤ 19 ∧
      t.pc = sitePC s.pc 9 ∧ t.status = .Running ∧ t.sp = s.sp - 272 ∧
      t.readReg64 .x0 = result .macos c.value ∧
      t.readReg64 (.gpr 19) = s.readReg64 .x0 ∧
      t.readReg64 (.gpr 20) = s.readReg64 .x1 ∧
      t.readReg64 (.gpr 21) = s.readReg64 .x2 ∧
      OutsideFrame (childState s) t .macos ∧ ABI (childState s) t := by
  obtain ⟨path, len, prefixRun, pc, active, mapped⟩ :=
    save_segment image space aligned frame live outside
  obtain ⟨t, trace, call, run, safe, bound, reached, stack, value, untouched, regs⟩ :=
    actual_call s.pc stop api (entryState s) c pc active (pc ▸ outside LocalCall.now.slot)
      mapped entry
  refine ⟨t, _, trace, prefixRun.append call, ?_, run, safe, bound, ?_, regs.2.1, stack,
    value, ?_, ?_, ?_, untouched, regs⟩
  · simp only [List.length_append, len, List.length_cons, List.length_nil]
  · rw [reached]
    change s.pc + 32#64 + 4#64 = s.pc + 36#64
    rw [BitVec.add_assoc]
    rfl
  · exact regs.2.2.2.1 19 (by decide)
  · exact regs.2.2.2.1 20 (by decide)
  · exact regs.2.2.2.1 21 (by decide)

end Now

end Discv5.ShellReceive.MacOS.ARM64
