import Proofs.Discv5ShellReceiveMacOSArm64RegistrationRoute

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

open Now (savedBase)

theorem link_changes (c : Context) (m : Memory) :
    Changes (fun _ => True) m (linkedMemory c m) := by
  have thread := stored (Changes.refl _ m) (atOffset c.sp 256) c.process.thread
  have bitmap := stored thread (atOffset c.sp 264) 0
  have cb := stored bitmap (atOffset c.sp 232) (LocalCall.target c.base .cleanup)
  have arg := stored cb (atOffset c.sp 240) (atOffset c.sp 208)
  have prior := stored arg (atOffset c.sp 248) (m.read64 (c.process.thread+8))
  exact stored prior (c.process.thread+8) (atOffset c.sp 232)

variable {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {due : Nat} {old : CancelState} {abi : SetupABI}
    {r : QueueOutput} {tr : Trace}

theorem Setup.read {p : Address} {n : Nat} (h : Setup s api exports process samples due old abi r tr u t)
    (initial : s.mem.canRead p n = true) : t.mem.canRead p n = true := by
  rw [h.callable.memory]
  apply (link_changes ..).readable
  apply (stored_changes ..).readable
  exact (wait_changes process h.entry.atWait).readable _ _ initial

structure RegistrationRun (s : State) (api : Address) (exports : String → Address)
    (process : ProcessView) (samples : ClockSamples) (due : Nat) (old : CancelState)
    (abi : SetupABI) (r : QueueOutput) (registration : Registration samples.origin due)
    (response : RegisterOutput registration) (choice : ABICompletion)
    (tr : Trace) (u t v : State) : Prop where
  setup : ∃ front suffix, tr.timed = front ++ suffix ∧
    Setup s api exports process samples due old abi r ⟨tr.start,front⟩ u t ∧
    RegisterRun (context s exports process) t registration response choice suffix v

open Discv5.ShellReceive.MacOSQueue (Fresh reserve reserve_preserves_socket)
open Discv5.ShellReceive (DescriptorTable Owns Socket)

theorem to_registration (e : TimerLoans s api exports process) (armed : samples.wait s = .timer due)
    {q : Queue} {table : DescriptorTable} {socket : Socket} (layout : HeadLayout s exports process q)
    (fresh : Fresh table q) (owner : Owns table socket) (old : CancelState)
    (abi : SetupABI) (r : QueueOutput) (opened : r.opened q)
    (fd : s.mem.canRead (savedBase s+208) 4 = true) (receipt : s.mem.canRead (savedBase s+128) 8 = true)
    (completed : Registration samples.origin due) (response : RegisterOutput completed) (choice : ABICompletion) :
    ∃ trace u t v, RegistrationRun s api exports process samples due old abi r completed response
      choice trace u t v ∧ trace.length ≤ 122 ∧ SavedFrame (Now.childState s) v ∧
      Active (context s exports process) v ∧ RegistrationRoute (context s exports process) v completed ∧
      v.readReg64 (.gpr 22) = 0 ∧ v.mem.canWrite (savedBase s) 272 = true ∧
      Kept u v ∧ OwnsQueue old table q ∧ Owns (reserve table q) socket ∧
      t.mem.read32 (savedBase s+208) = q.fd.toBitVec.truncate 32 ∧
      (t.readReg64 (.gpr 24)).toNat = due ∧
      v.mem = registerMemory (context s exports process)
        (timerRecord t.mem (savedBase s) (t.readReg64 (.gpr 24))) completed := by
  obtain ⟨start,w,x,run,k,saved,site,tick,word,_,_,ownership,retained⟩ :=
    to_timer e armed layout fresh owner old abi r opened
  obtain ⟨tail,v,call,n,act,spills,args,zero,dest,access,mem⟩ := registration e.area
    ⟨run.callable.active,site,run.callable.access⟩ (run.read fd) (run.read receipt) completed response choice
  refine ⟨⟨start.start,start.timed ++ tail⟩,w,x,v,⟨⟨start.timed,tail,rfl,run,call⟩⟩,?_,
    saved_trans saved spills,act,dest,zero,access,run.callable.args.trans args,ownership,retained,word,tick,mem⟩
  simp only [Trace.length,List.length_append] at *
  omega

end Timer

end Discv5.ShellReceive.MacOS.ARM64
