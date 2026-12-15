import Proofs.Discv5ShellReceiveMacOSArm64BeginWait

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSWait (plan)
open Discv5.ShellReceive.MacOSAbsoluteClock (modulus residue)
open Now (ClockLayout savedBase childState)
open Discv5.ShellNow.ARM64.System (Returned result)

structure ClockSamples where
  params : ClockInputs
  first : ABICompletion
  scale : ABICompletion
  continuous : ABICompletion
  before : Nat
  origin : Nat
  ordered : before ≤ origin
  nanoseconds : first.value.toNat =
    residue (before % modulus) params.scale.numerator / params.scale.denominator
  tick : continuous.value.toNat = origin % modulus

def deadline (s : State) := s.mem.read64 (s.readReg64 .x1)

def ClockSamples.wait (samples : ClockSamples) (s : State) :=
  plan samples.params.scale (deadline s).toNat
    (samples.params.scale.sample samples.before) samples.origin

theorem ClockSamples.scalar (samples : ClockSamples) :
    (result .macos samples.first.value).toNat = samples.params.scale.sample samples.before := by
  change (samples.first.value / 1000000#64).toNat = _
  rw [BitVec.toNat_udiv, samples.nanoseconds, Nat.div_div_eq_div_mul]
  rfl

structure StartTrace where
  entry : List Observation
  clock : List Discv5.ShellNow.ARM64.System.Observation
  decision : List Observation

def StartTrace.length (tr : StartTrace) := tr.entry.length + tr.clock.length + tr.decision.length

def StartRun (s : State) (api : Address) (exports : String → Address) (samples : ClockSamples)
    (tr : StartTrace) (t : State) : Prop :=
  ∃ v, Segment s.pc (s.readReg64 .lr) s tr.entry (childState s) ∧
    Returned .macos (LocalCall.now.target s.pc) api (LocalCall.now.link s.pc)
      samples.first (childState s) tr.clock v ∧
    DecisionRun s.pc (s.readReg64 .lr) exports v samples.params samples.scale samples.continuous
      tr.decision t

theorem start_run {s : State} {api : Address} {exports : String → Address}
    {process : ProcessView} (e : WaitLoans s api exports process) (samples : ClockSamples) :
    ∃ tr t, StartRun s api exports samples tr t ∧ tr.length ≤ 66 ∧
      WaitTarget s.pc t (samples.wait s) ∧ t.status = .Running ∧
      PollSpace s.pc (s.readReg64 .lr) exports t process ∧
      SavedFrame (childState s) t ∧ t.readReg64 (.gpr 19) = s.readReg64 .x0 ∧
      t.readReg64 (.gpr 20) = s.readReg64 .x1 ∧ t.readReg64 (.gpr 21) = s.readReg64 .x2 ∧
      t.mem = (Now.afterSaves s |>.write32 (savedBase s + 216) samples.params.numerator
        |>.write32 (savedBase s + 216 + 4) samples.params.denominator) := by
  have entry := Now.clock_grant e.clock e.live e.ordinary.idle.image e.save
  obtain ⟨v,path,clock,first,n,invoke,_,bound,pc,live,stack,now,ctx,due,event,frame,_⟩ :=
    Now.clock_entry samples.first e.ordinary.idle.image e.save
      (Discv5.Bucket.ARM64.sp_aligned e.clock.aligned) e.frame e.live e.ordinary.idle.outside entry
  have memory := Now.returned_memory entry invoke
  obtain ⟨loans,poll,deadlineEq,_⟩ := after_clock_loans e stack memory ctx due event
  obtain ⟨t,trace,run,m,target,active,sp,grants,kept,stores⟩ :=
    deadline_dispatch samples.params samples.scale samples.continuous samples.origin samples.tick pc live loans
  rw [deadlineEq,now,samples.scalar] at target
  have pointer : v.readReg64 (.gpr 21) = s.readReg64 .x2 := event
  rw [← pointer] at grants
  have setup := scale_poll_space poll sp kept stores grants
  have saved := (Now.held_over_clock stack frame).trans (scale_spills sp stores)
  refine ⟨⟨path,clock,trace⟩,t,⟨v,first,invoke,run⟩,?_,target,active,setup,saved,
    kept.socket.trans ctx,kept.deadline.trans due,kept.event.trans event,?_⟩
  · dsimp only [StartTrace.length]; omega
  · rw [stores,scaleMemory,memory,stack]; rfl

end Discv5.ShellReceive.MacOS.ARM64
