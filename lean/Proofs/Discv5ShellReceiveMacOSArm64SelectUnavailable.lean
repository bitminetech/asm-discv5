import Proofs.Discv5ShellReceiveMacOSArm64SelectError

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSQueue (CancelState)

namespace Timer

variable {c : Context} {s t u : State}

open Discv5.ShellReceive.MacOSQueue (Queue)
open Discv5.Bucket.ARM64 (read64_write64 read64_write64_disjoint write64_outside)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult readyDescriptorCount)
variable {origin due : Nat}

open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
open Discv5.ENREndpoint.ARM64 (canRead_slice)
open Now (savedBase ReturnedFrame)
variable {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {old : CancelState} {abi : TimerABI}
    {r : QueueOutput} {q : Queue} {req : ReceiveRequest}

open Discv5.ShellReceive (validError)

def WithoutSet (s : State) (api : Address) (exports : String → Address) (process : ProcessView)
    (samples : ClockSamples) (due : Nat) (old : CancelState) (q : Queue) (abi : TimerABI)
    (r : QueueOutput) (reg : Registration samples.origin due) (result : RegisterOutput reg)
    (wait : ABICompletion) (p : PairPollResult due samples.origin) (reply : PairOutput p)
    (choice : SetABI) (err : UInt32) (tr : Trace) (out : State) :=
  ∃ front tail z, tr.timed = front ++ tail ∧
    ThroughPoll s api exports process samples due old abi r reg result wait p reply ⟨tr.start,front⟩ z ∧
    NoSet (context s exports process) z old q err choice abi.lookup abi.release tail out

theorem timer_no_set (e : TimerLoans s api exports process)
    (armed : samples.wait s = .timer due) (table : DescriptorTable)
    (layout : HeadLayout s exports process q) (frame : s.mem.canRead (savedBase s) 272 = true)
    (b : Buffers s process req) (apart : SocketApart s process)
    (fresh : Fresh table q) (owner : Owns table req.socket) (old : CancelState)
    (abi : TimerABI) (r : QueueOutput) (opened : r.opened q)
    (reg : Registration samples.origin due) (result : RegisterOutput reg)
    (receipt : reg.copyout = some (registrationReceipt 0)) (wait : ABICompletion)
    (flags : BitVec 16) (nz : flags ≠ 0) (bad : flags ≠ 1)
    (response : PairOutput (PairPollResult.unreliableQueue (due := due)
      (origin := samples.origin) flags nz bad))
    (choice : SetABI) (err : UInt32) (valid : validError .macos err) :
    ∃ trace out, WithoutSet s api exports process samples due old q abi r reg result wait
      (.unreliableQueue flags nz bad) response choice err trace out ∧
      trace.length ≤ 198 ∧ ReturnedFrame s out ∧ EventImage out.mem (s.readReg64 .x2) (nativeIdle err) ∧
      Completion req (samples.wait s) samples.origin (nativeIdle err) ∧ nativeIdle err ≠ .idle 0 ∧
      Armed old table q due ∧ Owns (reserve table q) req.socket ∧ Disarmed old table q due ∧
      Owns table req.socket := by
  obtain ⟨start,z,run,n,saved,active,grant,memory,route,_,resource,retained,_⟩ :=
    through_poll e armed table layout frame b apart fresh owner old abi r opened reg result receipt wait
      (.unreliableQueue flags nz bad) response
  have fd := memory.effect.readable _ _ (canRead_slice _ _ 200 4 _ (by decide) frame)
  obtain ⟨tail,out,path,k,restored,image⟩ :=
    no_set e.area active route.1 grant e.wait.event route.2 fd err choice abi.lookup abi.release
  refine ⟨⟨start.start,start.timed ++ tail⟩,out,⟨start.timed,tail,z,rfl,run,path⟩,?_,
    Now.restored_entry saved restored,image,.selectAllocationError due armed err valid,
    native_idle_nonzero err valid,resource,retained,⟨.exitPoll ..,detached old fresh⟩,owner⟩
  simp only [Trace.length,List.length_append] at *
  omega

end Timer

end Discv5.ShellReceive.MacOS.ARM64
