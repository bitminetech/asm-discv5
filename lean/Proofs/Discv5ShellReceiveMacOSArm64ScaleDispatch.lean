import Proofs.Discv5ShellReceiveMacOSArm64TimebaseFrame
import Proofs.Discv5ShellReceiveMacOSArm64Arguments

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

structure ScaleLoans (base stop event : Address) (exports : String → Address)
    (process : ProcessView) (s : State) : Prop where
  frame : ErrorLoans base stop exports process s.sp event s.mem
  space : WritableSpan base (s.sp + 216) 8
  timebase : s.mem.canWrite (s.sp + 216) 8 = true
  low : s.mem.canRead (s.sp + 216) 4 = true
  high : s.mem.canRead (s.sp + 220) 4 = true
  deadline : s.mem.canRead (s.readReg64 (.gpr 20)) 8 = true
  aligned : s.spAligned = true
  slide : (base - Linked.base) &&& 0xfff#64 = 0

def currentDeadline (s : State) := s.mem.read64 (s.readReg64 (.gpr 20))

def ScaleRun (base stop : Address) (exports : String → Address) (s : State)
    (params : ClockInputs) (abi : ABICompletion) (trace : List Observation) (t : State) : Prop :=
  let v := timebaseArgs s
  let api := atTimebase base exports v
  let ret := returnedTimebase base exports v params abi
  ∃ front stub suffix,
    trace = front ++ stub ++ suffix ∧ Segment base stop s front (beforeTimebase base v) ∧
    ImportedExec base (base - Linked.base) timebaseImport (beforeTimebase base v) stub api ∧
    api.pc = exports "_mach_timebase_info" ∧ request .timebase api = .timebase (s.sp + 216) ∧
    Segment base stop ret suffix t ∧ front.length = 4 ∧ suffix.length ≤ 10 ∧
    ClockReads ret.sp suffix ∧ t.mem = ret.mem ∧ t.sp = ret.sp

def scaleMemory (s : State) (params : ClockInputs) : Memory :=
  (timebaseReturn s.mem (s.sp + 216) params.numerator params.denominator).memory

theorem scale_run {base stop event : Address} {s : State} {exports : String → Address}
    {process : ProcessView} (params : ClockInputs) (abi : ABICompletion)
    (start : s.pc = sitePC base 9) (live : s.status = .Running)
    (h : ScaleLoans base stop event exports process s) :
    ∃ t trace, ScaleRun base stop exports s params abi trace t ∧ trace.length ≤ 17 ∧
      t.pc = sitePC base (firstGuardTarget params (currentDeadline s) (s.readReg64 .x0)) ∧
      t.status = .Running ∧ t.sp = s.sp ∧
      ErrorLoans base stop exports process s.sp event t.mem ∧
      t.readReg64 (.gpr 22) = s.readReg64 .x0 ∧ t.readReg64 (.gpr 23) = currentDeadline s ∧
      t.mem.read32 (s.sp + 220) = params.denominator ∧
      t.mem.read32 (s.sp + 216) = params.numerator ∧
      Kept s t ∧ t.mem = scaleMemory s params ∧ ∀ p n, s.mem.canRead p n = true → t.mem.canRead p n = true := by
  have outside := h.frame.idle.outside
  let v := timebaseArgs s
  obtain ⟨pre, three, args, atCall, active, arg, sample, due, _, _⟩ :=
    timebase_args h.frame.idle.image live start h.deadline outside
  have away : v.pc ≠ stop := atCall ▸ outside ⟨12, by decide⟩
  obtain ⟨stub, call, transfer, jumps, symbol, requestEq, afterPC, ok, sp, now, deadline,
      denominator, numerator⟩ :=
    timebase_call (s := v) params abi h.frame.idle.image active atCall away h.frame.imports h.slide arg
  let u := returnedTimebase base exports v params abi
  obtain ⟨frame, read⟩ := timebase_frame (s := v) params abi h.frame h.space
  change u.sp = s.sp at sp
  have high : u.mem.read32 (u.sp + 220) = params.denominator := by rw [sp]; exact denominator
  have readable : u.mem.canRead (u.sp + 220) 4 = true := by rw [sp]; exact read _ _ h.high
  have aligned : u.spAligned = true := by unfold State.spAligned; rw [sp]; exact h.aligned
  obtain ⟨math, six, evaluate, reads, branchPC, running, memory, stack, maximum, _, now', deadline'⟩ :=
    horizon_run params frame.idle.image ok afterPC outside aligned readable high
  let w := machinePrefix base u horizonBlock 6
  have sampleEq : w.readReg64 (.gpr 22) = s.readReg64 .x0 := now'.trans (now.trans sample)
  have dueEq : w.readReg64 (.gpr 23) = currentDeadline s := deadline'.trans (deadline.trans due)
  have mapped : Loaded Linked.words base w.mem := by
    change w.mem = u.mem at memory
    rw [memory]
    exact frame.idle.image
  obtain ⟨t, tail, bound, choose, quiet, result, done, finalMem, finalSP, finalRegs⟩ :=
    first_guard_run params _ _ mapped running outside branchPC maximum dueEq sampleEq
  refine ⟨t, _, ⟨_, _, _, rfl, args.append call, transfer, symbol, requestEq, evaluate.append choose,
      by simp [three],by rw [List.length_append];omega,reads.extend quiet,
      finalMem.trans memory,finalSP.trans stack⟩,
    ?_, result, done, finalSP.trans (stack.trans sp), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil, three, jumps, six]
    omega
  · rw [finalMem, memory]; exact frame
  · change t.regs.read 22 = _
    rw [finalRegs]; exact sampleEq
  · change t.regs.read 23 = _
    rw [finalRegs]; exact dueEq
  · rw [finalMem, memory]; exact denominator
  · rw [finalMem, memory]; exact numerator
  · have args : Kept s w := by
      have load := horizon_load base u params aligned readable high
      simp only [w, machinePrefix, horizonBlock, List.take, List.foldl_cons, List.foldl_nil, load]
      exact ⟨rfl,rfl,rfl⟩
    exact args.trans (Kept.of_regs finalRegs)
  · rw [finalMem, memory]; rfl
  · rw [finalMem, memory]; exact read

end Discv5.ShellReceive.MacOS.ARM64
