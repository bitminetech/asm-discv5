import ImportedProofs.Secp256k1PointMul.ARM64.Return
import ImportedProofs.Secp256k1PointMul.ARM64.Platform

namespace Discv5.Imported.Secp256k1PointMul.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open Secp256k1PointDouble (Valid montgomeryPoint)
open Secp256k1PointAdd (affine)

def inputPoint {base : Word} (inv : Invocation base) := pointAt inv.cpu.mem (source inv.cpu).base
def outputPoint {base : Word} (inv : Invocation base) (out : Arm64.State) :=
  pointAt out.mem (destination inv.cpu).base

structure Output {base : Word} (inv : Invocation base) (out : Arm64.State) : Prop where
  value : affine (outputPoint inv out) = scalarMul (affine (inputPoint inv)) (scalarAt inv.cpu)
  valid : Valid (outputPoint inv out)
  reduced : Reduced out.mem (destination inv.cpu).base

def instructionCount : Nat := 40 + 256 * iterationCount + 18 + 8

structure PublicStages {base : Word} (inv : Invocation base)
    (trace : List InstructionObservation) (out : Arm64.State) : Prop where
  phases : ∃ finishing loopTrace,
    LoopTrace inv 256 (loopEntry inv.cpu) loopTrace finishing ∧
    RoundState inv finishing 0 ∧
    PublishState inv finishing (runDecoded publications finishing) (base + 332) ∧
    out = runDecoded unwind (runDecoded publications finishing) ∧
    trace = ((entryEvents inv.cpu ++ loopTrace) ++ decodedEvents publications finishing) ++
      decodedEvents unwind (runDecoded publications finishing)

structure SerialEffect {base : Word} (inv : Invocation base)
    (trace : List InstructionObservation) (out : Arm64.State) : Prop where
  run : LinkedExecution (images base) inv.cpu trace out
  steps : trace.length = instructionCount
  returned : Returned inv.cpu out
  machine : ScalarPlatform inv.cpu out
  output : Output inv out
  frame : ∀ p, ¬ (stack inv.cpu).Contains p → ¬ (destination inv.cpu).Contains p →
    out.mem.cells p = inv.cpu.mem.cells p
  traces : PublicStages inv trace out

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem execute_serial {base : Word} (inv : Invocation base) :
    ∃ events out, SerialEffect inv events out := by
  obtain ⟨entryRun, entryCount, start⟩ := begin_loop inv
  obtain ⟨loopTrace, finishing, loopRun, loopCount, done, seen⟩ := run_remaining start (by decide)
  obtain ⟨stored, published, vx, vy, vz⟩ := publish inv done
  obtain ⟨unwound, returned, sameMem⟩ := unwind_at inv published
  let t := runDecoded unwind (runDecoded publications finishing)
  have run := ((entryRun.append loopRun).append stored).append unwound
  have point : outputPoint inv t = pointAt finishing.mem (accumulator inv.cpu).base := by
    change montgomeryPoint (ValueAt t.mem (destination inv.cpu).base)
      (ValueAt t.mem ((destination inv.cpu).base + 32))
      (ValueAt t.mem ((destination inv.cpu).base + 64)) = _
    rw [show t.mem = _ from sameMem, vx, vy, vz]
    rfl
  refine ⟨_, t, ⟨run, ?_, returned, linked_platform run,
    ⟨?_, point.symm ▸ done.accumulatorPoint.1, ?_⟩, ?_,
    ⟨finishing, loopTrace, seen, done, published, rfl, rfl⟩⟩⟩
  · simp only [instructionCount, List.length_append, entryCount, loopCount, decodedEvents_length]
    rfl
  · rw [point]
    simpa only [Nat.pow_zero, Nat.div_one, inputPoint] using done.accumulatorPoint.2
  · rw [show t.mem = _ from sameMem]
    exact ⟨vx.symm ▸ done.accumulatorReduced.x, vy.symm ▸ done.accumulatorReduced.y,
      vz.symm ▸ done.accumulatorReduced.z⟩
  · intro p stackAway outputAway
    rw [show t.mem = _ from sameMem]
    exact (published.frame p outputAway).trans (done.active.readonly p stackAway)

abbrev Environment {base : Word} (inv : Invocation base) :=
  BorrowEnvironment (scopeAt base inv.cpu) (fun _ => True)

structure CallResult {base : Word} (inv : Invocation base) (out : Arm64.State) : Prop where
  returned : Returned inv.cpu out
  vectors : out.vregs = inv.cpu.vregs
  fpsr : out.fpsr = inv.cpu.fpsr
  tls : out.tpidrEl0 = inv.cpu.tpidrEl0
  output : Output inv out
  frame : ∀ p, (scopeAt base inv.cpu).protected p → ¬ (scopeAt base inv.cpu).exclusive p →
    out.mem.cells p = inv.cpu.mem.cells p

theorem Output.sameDestination {base : Word} {inv : Invocation base} {s t : Arm64.State}
    (h : Output inv s) (cells : ∀ p, (destination inv.cpu).Contains p → s.mem.cells p = t.mem.cells p) :
    Output inv t := by
  have eq : outputPoint inv s = outputPoint inv t := point_equal inv.outputValid (by rfl) cells
  exact ⟨(congrArg affine eq).symm.trans h.value, eq ▸ h.valid,
    reduced_equal inv.outputValid (by rfl) (fun p hp => (cells p hp).symm) h.reduced⟩

theorem SerialEffect.scheduled {base : Word} {inv : Invocation base}
    {events : List InstructionObservation} {serial : Arm64.State}
    (proof : SerialEffect inv events serial) (env : Environment inv) (tick : Nat) :
    ∃ out, LinkedSchedule (images base) env tick inv.cpu events out ∧ CallResult inv out ∧
      (∀ e ∈ events, e.pc ≠ inv.cpu.readReg64 .lr) ∧
      (∀ e ∈ events, CallAccess (scopeAt base inv.cpu) (observedAccessEvent e)) := by
  obtain ⟨out, schedule, cpu, cells⟩ :=
    proof.run.scheduled env inv.permissions tick inv.cpu rfl (fun _ _ => rfl)
  have output := proof.output.sameDestination fun p inside => cells p (Or.inr (Or.inr inside))
  have eq := locality_state_of_projection serial out cpu
  have pc := congrArg Arm64.State.pc eq
  have live := congrArg Arm64.State.status eq
  have sp := congrArg Arm64.State.sp eq
  have registers (r : Arm64.Reg) : out.readReg64 r = serial.readReg64 r :=
    (congrArg (fun s : Arm64.State => s.readReg64 r) eq).trans
      ((locality_overlay_read64 _ _ _).trans (by cases r <;> rfl))
  have vectors := congrArg Arm64.State.vregs eq
  have fpsr := congrArg Arm64.State.fpsr eq
  have tls := congrArg Arm64.State.tpidrEl0 eq
  refine ⟨out, schedule, ⟨⟨pc.trans proof.returned.pc, live.trans proof.returned.live,
    sp.trans proof.returned.sp, fun i => (registers _).trans (proof.returned.registers i),
    (registers _).trans proof.returned.platform⟩, vectors.trans proof.machine.vectors,
    fpsr.trans proof.machine.fpsr, tls.trans proof.machine.tls, output, ?_⟩,
    trace_before_return proof.run inv.codeValid inv.returnOutside, proof.run.borrowed_accesses inv.permissions⟩
  intro p held other
  exact (cells p held).symm.trans (proof.frame p (fun h => other (Or.inl h)) (fun h => other (Or.inr h)))

end Discv5.Imported.Secp256k1PointMul.ARM64
