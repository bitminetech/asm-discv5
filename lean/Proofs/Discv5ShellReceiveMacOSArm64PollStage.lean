import Proofs.Discv5ShellReceiveMacOSArm64Attach

namespace Discv5.ShellReceive.MacOS.ARM64

variable {watch : BitVec 64 → Prop}

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult)
open Now (savedBase)

open Discv5.ShellNow.ARM64.System (sitePC)

namespace Timer

variable {c : Context} {s t : State} {n : Nat} {op : NativeService} {site : Service.Site n op}
    {arg : Request} {abi : ABICompletion} {r : ServiceReturn} {tr : List Observation} {l : Loader}

open Discv5.ShellReceive (DescriptorTable Owns)
open Discv5.ShellReceive.MacOSQueue (Fresh reserve reserve_preserves_socket)
open Discv5.ENREndpoint.ARM64 (canRead_slice)

variable {api : Address} {exports : String → Address} {p : ProcessView}
    {samples : ClockSamples} {due : Nat} {req : ReceiveRequest} {table : DescriptorTable}
    {q : Queue} {r : QueueOutput} {reg : Registration samples.origin due}
    {poll : PairPollResult due samples.origin} {u : State} {start : StartTrace}

def Loader.polled (l : Loader) (c : Context) :=
  ((l.setup c).advance c Service.installTimer.image).advance c Service.pairPoll.image

def pollChecks (c : Context) (old : CancelState) (abi : TimerABI) (r : QueueOutput)
    {origin due : Nat} (reg : Registration origin due) (result : RegisterOutput reg)
    (wait : ABICompletion) {poll : PairPollResult due origin} (out : PairOutput poll) :=
  setupChecks c old abi.setup r ++
    [expects (.common .armQueue) (timerRequest c (r.value.truncate 32)) c.sp
      (sitePC c.base 78) abi.install (fun dest reply => reply = registerReply c dest reg result),
      pairCheck c out wait]

theorem poll_stage (e : TimerLoans s api exports p) (entry : Entry s u exports p samples due)
    (initial : StartRun s api exports samples start u)
    (layout : HeadLayout s exports p q) (frame : s.mem.canRead (savedBase s) 272 = true)
    (b : Buffers s p req) (apart : SocketApart s p)
    (fresh : Fresh table q) (owner : Owns table req.socket)
    (old : CancelState) (abi : TimerABI) (opened : r.opened q)
    (reg : Registration samples.origin due) (result : RegisterOutput reg)
    (receipt : reg.copyout = some (registrationReceipt 0))
    (wait : ABICompletion) (out : PairOutput poll)
    (current : LoadedAt (context s exports p) u l) (area : LoadArea watch (context s exports p))
    (handler : HandlerArea watch (context s exports p))
    (socket : ∀ a, (Binding.LoaderByte (s.pc-Linked.base) (savedBase s) a ∨ watch a) → Apart a (s.readReg64 .x0) 8) :
    let c := context s exports p
    ∃ timed z, ThroughPoll s api exports p samples due old abi r reg result wait poll out ⟨start,timed⟩ z ∧
      timed.length ≤ 74 ∧ SavedFrame (Now.childState s) z ∧ Active c z ∧
      ReleaseSpace c z.mem old q ∧ TimerMemory s z p ∧ PairRoute c z poll ∧ z.readReg64 (.gpr 23) = 0 ∧
      Armed old table q due ∧ Owns (reserve table q) req.socket ∧
      reg.timer.Due due ∧ reg.timer.ActivationValid samples.origin ∧
      Stage watch c u z l (l.polled c) 122 (pollChecks c old abi r reg result wait out) := by
  let c := context s exports p
  obtain ⟨thread,_⟩ := layout.keep entry.atWait
  have writable := ((wait_changes p entry.atWait).writable _ _).trans e.wait.frame
  obtain ⟨lead,t,run,n,state,first⟩ := setup_stage e.area entry.active entry.site entry.read
    writable thread old abi.setup r opened current area handler
  have setup : Setup s api exports p samples due old abi.setup r ⟨start,lead⟩ u t :=
    ⟨initial,entry,run,state⟩
  obtain ⟨mid,v,arm,k,active,spills,args,zero,dest,write,mem,second⟩ :=
    registration_stage e.area ⟨state.active,state.pc,state.access⟩
      (setup.read (canRead_slice _ _ 208 4 _ (by decide) frame))
      (setup.read (canRead_slice _ _ 128 8 _ (by decide) frame)) reg result abi.install first.loaded area
  have installed : RegistrationRun s api exports p samples due old abi.setup r reg result abi.install
      ⟨start,lead ++ mid⟩ u t v := ⟨⟨lead,mid,rfl,setup,arm⟩⟩
  have grant := installed.release e layout opened frame mem
  have effect := installed.effect (abi := abi) (state.args.trans args) mem
  have fd := effect.socket_word b apart
  obtain ⟨pc,clean⟩ := installed_timer dest receipt
  have separate : SocketArea watch c v := by
    intro addr m
    rw [effect.socket];exact socket addr m
  obtain ⟨tail,z,path,j,live,saved,keep,route,err,delta,last⟩ :=
    pair_stage e.area ⟨active,pc,write⟩ (effect.socket_read e) (effect.effect.readable _ _ frame)
      zero clean poll out wait second.loaded area separate
  have descriptor : v.mem.read32 (savedBase s+208) = r.value.truncate 32 := by
    refine grant.fd.trans ?_
    rw [← opened.1]
    simp [pollWord,BitVec.zeroExtend,BitVec.truncate,BitVec.setWidth_setWidth_of_le]
  have after : Changes (working c) t.mem z.mem := by
    refine Changes.trans ?_ delta
    rw [mem]
    exact (record_work c _ _).trans (register_work _ _ reg)
  obtain ⟨time,valid⟩ := Registration.active_or_enqueued receipt
  refine ⟨(lead ++ mid) ++ tail,z,⟨⟨lead ++ mid,tail,u,t,v,rfl,installed,path,fd,descriptor,after⟩⟩,
    by simp only [List.length_append];omega,
    saved_trans (saved_trans (saved_trans entry.atWait.saved state.saved) spills) saved,
    live,grant.preserve e.area delta,effect.use keep delta,route,err,⟨owns_queue old fresh,.arm ..⟩,
    reserve_preserves_socket table q req.socket fresh owner,time,valid,?_⟩
  unfold registerCheck at second
  rw [state.descriptor] at second
  exact (first.append second).append last

end Timer

end Discv5.ShellReceive.MacOS.ARM64
