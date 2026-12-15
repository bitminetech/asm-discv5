import Proofs.Discv5ShellReceiveMacOSArm64CancelCallback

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

variable {p : Address} {x y : BitVec 32} {m n : Memory}

open Cleanup (FreeClose FreeABI Scratch CloseResult closeWrites)


open Now (stackBase)
variable {table : DescriptorTable} {f : Fallback samples due q}
    {completion : SelectCompletion due samples.origin} {out : SelectOutput completion} {tr : Trace}


/-- Only the call and its import transfer have occurred. No native return
or continued execution of the caller is part of this prefix. -/
structure Suspended {slot : Nat} {op : NativeService} (c : Context) (i : Service.Site slot op)
    (s : State) (arg : Request) (trace : List Observation) (v : State) : Prop where
  start : s.pc = sitePC c.base slot
  path : ∃ stub, trace = [observe (invocationInstruction i.image) s] ++ stub ∧
    Service.Call i c.base c.stop c.exports s stub
  state : v = Service.platform i c.base c.exports s
  live : v.status = .Running
  target : v.pc = c.exports op.symbol
  args : request op v = arg
  memory : v.mem = s.mem
  stack : v.sp = c.sp
  link : v.readReg64 .lr = sitePC c.base (slot+1)

theorem enter_service {slot : Nat} {op : NativeService} (i : Service.Site slot op) (h : Active c s)
    (pc : s.pc = sitePC c.base slot) (arg : Request) (args : request op s = arg) :
    ∃ trace v, Suspended c i s arg trace v ∧ trace.length = 4 := by
  obtain ⟨stub,n,run,live⟩ := Service.enter i h.loans.idle.image h.loans.idle.outside h.loans.imports
    h.slide pc h.live
  exact ⟨_,_,⟨pc,⟨stub,rfl,run⟩,rfl,live,run.target,run.args.trans args,run.memory,
    run.stack.trans h.stack,run.link⟩,by simp [n]⟩

def CleanupReady (c : Context) (m : Memory) (q : Queue) (p : Address) :=
  Handler c m q p ∧
  ∀ s, Dispatch c m s → ∀ free abi,
    ∃ trace t, CallbackRun c s q p free abi trace t ∧ trace.length ≤ 15 ∧ CallbackExit c s t q

theorem Handler.ready (h : Handler c m q p) (a : Area c)
    (slide : (c.base - Linked.base) &&& 0xfff#64 = 0)
    (tls : ∀ i < 8, Apart (c.process.thread+8+BitVec.ofNat 64 i) c.process.errnoAddress 4) :
    CleanupReady c m q p :=
  ⟨h,fun _ d => cancel_callback d h a slide tls⟩

def AtRegistration (s : State) (api : Address) (exports : String → Address) (process : ProcessView)
    (samples : ClockSamples) (due : Nat) (old : CancelState) (abi : SetupABI)
    (r : QueueOutput) (q : Queue) (tr : Trace) (v : State) :=
  let c := context s exports process
  ∃ front mid tail u t w, tr.timed = front ++ mid ++ tail ∧
    Setup s api exports process samples due old abi r ⟨tr.start,front⟩ u t ∧
    Segment c.base c.stop t mid w ∧
    Suspended c Service.installTimer w (timerRequest c (timerFD q)) tail v ∧
    v.mem = timerRecord t.mem c.sp (t.readReg64 (.gpr 24)) ∧
    (t.readReg64 (.gpr 24)).toNat = due

theorem registration_prefix (e : TimerLoans s api exports process) (armed : samples.wait s = .timer due)
    (layout : HeadLayout s exports process q) (frame : s.mem.canRead (savedBase s) 272 = true)
    (fresh : Fresh table q) (owner : Owns table req.socket) (old : CancelState)
    (abi : SetupABI) (r : QueueOutput) (opened : r.opened q) :
    ∃ tr v, AtRegistration s api exports process samples due old abi r q tr v ∧ tr.length ≤ 118 ∧
      CleanupReady (context s exports process) v.mem q 0 ∧ OwnsQueue old table q ∧
      Owns (reserve table q) req.socket ∧ (old = .enabled →
        Ownership old ⟨.callable q,reserve table q,old,q.handler⟩
          ⟨.cancelled,table,.enabled,q.previousHandler⟩) := by
  obtain ⟨start,u,t,run,n,_,pc,tick,_,_,_,resource,retained⟩ :=
    to_timer e armed layout fresh owner old abi r opened
  have space := run.release layout opened frame
  obtain ⟨mid,w,path,k,point,args,mem,_,_⟩ := prepare e.area
    ⟨run.callable.active,pc,run.callable.access⟩ space.close.queue
  rw [space.fd] at args
  obtain ⟨tail,v,call,j⟩ := enter_service Service.installTimer point.active point.pc _ args
  have effect : Changes (working (context s exports process)) t.mem v.mem := by
    rw [call.memory,mem]; exact record_work (context s exports process) _ _
  have handler := (space.preserve e.area effect).handler ((run.record frame).work e.area effect)
    layout.handler (effect.readable _ _ (run.read layout.area.readable))
  refine ⟨⟨start.start,start.timed ++ mid ++ tail⟩,v,
    ⟨start.timed,mid,tail,u,t,w,rfl,run,path,call,call.memory.trans mem,tick⟩,?_,
    handler.ready e.area point.active.slide space.tls,resource,retained,
    fun enabled => Lifetime.cancel_before_arm enabled fresh⟩
  simp only [Trace.length,List.length_append] at *
  omega

end Timer

end Discv5.ShellReceive.MacOS.ARM64
