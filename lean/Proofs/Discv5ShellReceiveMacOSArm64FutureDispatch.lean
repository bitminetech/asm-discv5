import Proofs.Discv5ShellReceiveMacOSArm64SampleRoute
import Proofs.Discv5ShellReceiveMacOSArm64ScaleDispatch

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)


set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

def FutureRun (base stop : Address) (exports : String → Address) (s : State)
    (abi : ABICompletion) (trace : List Observation) (t : State) : Prop :=
  let api := atContinuous base exports s
  let ret := returnedContinuous base exports s abi
  let ins := invocationInstruction continuousImport
  ∃ stub tail,
    trace = [observe ins s] ++ stub ++ tail ∧
    Segment base stop s [observe ins s] (beforeContinuous base s) ∧
    ImportedExec base (base - Linked.base) continuousImport (beforeContinuous base s) stub api ∧
    api.pc = exports "_mach_continuous_time" ∧ request .continuous api = .continuous ∧
    Segment base stop ret tail t ∧ tail.length ≤ 17 ∧ ClockReads ret.sp tail ∧
    s.pc = sitePC base 23 ∧ s.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ Kept s t

theorem future_dispatch {base stop : Address} {s : State} {exports : String → Address}
    (params : ClockInputs) (abi : ABICompletion) (deadline sample : Address)
    (image : Loaded Linked.words base s.mem) (live : s.status = .Running)
    (pc : s.pc = sitePC base 23) (outside : ∀ i : Slot, sitePC base i.val ≠ stop)
    (mapped : ResolvedImports (base - Linked.base) exports s.mem)
    (slide : (base - Linked.base) &&& 0xfff#64 = 0)
    (aligned : s.spAligned = true)
    (numRead : s.mem.canRead (s.sp + 216) 4 = true)
    (denRead : s.mem.canRead (s.sp + 220) 4 = true)
    (numValue : s.mem.read32 (s.sp + 216) = params.numerator)
    (denValue : s.mem.read32 (s.sp + 220) = params.denominator)
    (now : s.readReg64 (.gpr 22) = sample) (due : s.readReg64 (.gpr 23) = deadline) :
    ∃ t trace, FutureRun base stop exports s abi trace t ∧ trace.length ≤ 21 ∧
      WaitTarget base t (futurePlan params deadline sample abi.value) ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ Kept s t := by
  let v := returnedContinuous base exports s abi
  obtain ⟨stub, call, transfer, count, symbol, requestEq, afterPC, active, sp, tick, memory,
      savedNow, savedDue⟩ :=
    continuous_call abi image live pc (pc ▸ outside ⟨23, by decide⟩) mapped slide
  obtain ⟨math, n, evaluate, reads, next, running, stable, stack, num, units, raw, rounded, first, last⟩ :=
    sampled_run (s := v) params image active afterPC outside aligned numRead denRead numValue denValue
  let w := machinePrefix base v sampledRawBlock 6
  have loaded : Loaded Linked.words base w.mem := by
    change w.mem = v.mem at stable
    rw [stable]
    exact image
  have tickValue : w.readReg64 .x0 = v.readReg64 .x0 := by
    have load := sample_load base v params aligned numRead denRead numValue denValue
    simp only [w, machinePrefix, sampledRawBlock, List.take, List.foldl_cons, List.foldl_nil, load]
    rfl
  obtain ⟨t, path, bound, run, quiet, result, done, finalMem, finalSP, kept⟩ :=
    future_guard_run loaded running next outside params deadline sample (v.readReg64 .x0)
      num units raw rounded (first.trans (savedNow.trans now)) (last.trans (savedDue.trans due)) tickValue
  have args : Kept s w := by
    have load := sample_load base v params aligned numRead denRead numValue denValue
    simp only [w, machinePrefix, sampledRawBlock, List.take, List.foldl_cons, List.foldl_nil, load]
    exact ⟨rfl,rfl,rfl⟩
  refine ⟨t, _, ⟨stub, _, rfl, call, transfer, symbol, requestEq, evaluate.append run,
    by rw [List.length_append];omega,reads.extend quiet,pc,live,finalMem.trans (stable.trans memory),
    finalSP.trans (stack.trans sp),args.trans kept⟩, ?_,
    result, done, finalMem.trans (stable.trans memory), finalSP.trans (stack.trans sp), args.trans kept⟩
  simp only [List.length_append, List.length_cons, List.length_nil, count, n]
  omega

end Discv5.ShellReceive.MacOS.ARM64
